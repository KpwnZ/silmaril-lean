#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../../.." && pwd)
read -r image platform release < <(python3 -c '
import json, sys
with open(sys.argv[1]) as source:
    ref = json.load(source)
print(ref["runtime"]["image"], ref["runtime"]["platform"], ref["release"])
' "$root/docs/projects/redis-c1/reference.json")

docker run --rm -i --network host --platform "$platform" --entrypoint sh "$image" -s -- "$release" <<'PROBE'
set -eu
release=$1
case "$(redis-server --version)" in
    *" v=$release "*) ;;
    *) echo 'Unexpected redis-server version' >&2; exit 1 ;;
esac

dir=$(mktemp -d)
cd "$dir"
redis-server --port 0 --unixsocket "$dir/redis.sock" --databases 1 \
    --save '' --appendonly no --enable-debug-command local > server.log 2>&1 &
pid=$!
trap 'kill "$pid" 2>/dev/null || true; wait "$pid" || true' EXIT
redis() { redis-cli -s "$dir/redis.sock" -e --raw "$@"; }

for retry in $(seq 100); do
    [ "$(redis PING 2>/dev/null)" = PONG ] && break
    sleep 0.05
done
[ "$(redis PING)" = PONG ] || { cat server.log >&2; exit 1; }

expect() {
    wanted=$1
    shift
    if ! actual=$(redis "$@") || [ "$actual" != "$wanted" ]; then
        printf '%s expected [%s], got [%s]\n' "$*" "$wanted" "$actual" >&2
        exit 1
    fi
}
expect_error() {
    wanted=$1
    shift
    if actual=$(redis "$@" 2>&1) || [ "$actual" != "$wanted" ]; then
        printf '%s expected error [%s], got [%s]\n' "$*" "$wanted" "$actual" >&2
        exit 1
    fi
}

expect OK DEBUG SET-ACTIVE-EXPIRE 0
expect OK EVAL '
    local r = redis.call
    local future = tonumber(r("TIME")[1]) + 600
    local deadline = future * 1000 + 500
    local function decimal(n) return string.format("%.0f", n) end
    local fixtures = {
        {"SET", "string", "value"}, {"LPUSH", "list", "value"},
        {"HSET", "hash", "field", "value"}, {"SADD", "set", "member"},
        {"ZADD", "zset", "1", "member"}, {"ARSET", "array", 0, "value"},
        {"XADD", "stream", "1-0", "field", "value"}
    }
    for _, command in ipairs(fixtures) do
        local key = command[2]
        r(unpack(command))
        assert(r("PTTL", key) == -1, key)
        assert(r("EXPIREAT", key, decimal(future), "nx") == 1, key)
        assert(r("PEXPIREAT", key, decimal(deadline), "XX", "GT") == 1, key)
        assert(r("PEXPIREAT", key, decimal(deadline), "GT") == 0, key)
        assert(r("PEXPIREAT", key, decimal(deadline), "LT") == 0, key)
        assert(r("PEXPIREAT", key, decimal(deadline)) == 1, key)
        assert(r("PEXPIRETIME", key) == deadline, key)
        assert(r("EXPIRETIME", key) == future + 1, key)
        assert(r("PERSIST", key) == 1, key)
        assert(r("PERSIST", key) == 0, key)
        assert(r("PEXPIREAT", key, decimal(deadline), "LT") == 1, key)
    end
    assert(r("GET", "string") == "value")
    assert(r("APPEND", "string", "!") == 6)
    assert(r("GETRANGE", "string", -2, -1) == "e!")
    assert(r("SETRANGE", "string", 5, "?") == 6)
    assert(r("PEXPIRETIME", "string") == deadline)
    local same = r("GET", "string")
    r("SET", "string", same)
    assert(r("PEXPIRETIME", "string") == -1)
    assert(r("LPUSH", "list", "first", "second") == 3)
    assert(r("LPOP", "list") == "second")
    assert(r("LPOP", "list") == "first")
    assert(r("PEXPIRETIME", "list") == deadline)
    assert(r("LPOP", "list") == "value")
    assert(r("PEXPIRETIME", "list") == -2)
    local wrong = redis.pcall("GET", "hash")
    assert(string.find(wrong.err, "WRONGTYPE") == 1)
    assert(r("PEXPIRETIME", "hash") == deadline)
    assert(r("ZSCORE", "zset", "member") == "1")
    local scores = r("ZMSCORE", "zset", "member", "missing", "member")
    assert(scores[1] == "1" and not scores[2] and scores[3] == "1")
    assert(r("ZCOUNT", "zset", "(1", "+inf") == 0)
    assert(r("ZCOUNT", "zset", "-inf", "1") == 1)
    assert(r("ZREM", "zset", "missing") == 0)
    assert(r("PEXPIRETIME", "zset") == deadline)
    assert(r("ZREM", "zset", "member", "member") == 1)
    assert(r("PEXPIRETIME", "zset") == -2)
    r("SET", "stream", "replacement")
    assert(r("PEXPIRETIME", "stream") == -1)
    assert(r("DEL", "string", "hash", "hash", "set", "array", "stream") == 5)
    return "OK"
' 0

# Exercise the same logical score bounds and last-member removal in a B+ tree.
expect OK CONFIG SET zset-max-listpack-entries 0
expect OK EVAL '
    local r = redis.call
    local key = "large-zset"
    local deadline = (tonumber(r("TIME")[1]) + 600) * 1000
    assert(r("ZADD", key, "-inf", "low", 0, "zero", "+inf", "high") == 3)
    assert(r("OBJECT", "ENCODING", key) == "btree")
    assert(r("PEXPIREAT", key, string.format("%.0f", deadline)) == 1)
    assert(r("ZCOUNT", key, "-inf", "+inf") == 3)
    assert(r("ZCOUNT", key, "(-inf", "(+inf") == 1)
    assert(r("ZCOUNT", key, "+inf", "-inf") == 0)
    assert(r("ZREM", key, "low", "high", "low") == 2)
    assert(r("PEXPIRETIME", key) == deadline)
    assert(r("ZREM", key, "zero") == 1)
    assert(r("PEXPIRETIME", key) == -2)
    return "OK"
' 0

# Wait until the absolute deadline has passed, using TIME to avoid relying on a
# particular process wake-up time. DBSIZE does not look up either retained key.
expect OK SET overdue value
expect OK SET other retained
sec=$(redis TIME | head -n 1)
deadline=$((sec + 2))
expect 1 EXPIREAT overdue "$deadline"
expect 1 EXPIREAT other "$deadline"
for retry in $(seq 200); do
    [ "$(redis TIME | head -n 1)" -gt "$deadline" ] && break
    sleep 0.05
done
[ "$(redis TIME | head -n 1)" -gt "$deadline" ]
expect 2 DBSIZE
expect_error 'ERR value is not an integer or out of range' GETRANGE overdue 0 9223372036854775808
expect_error 'ERR offset is out of range' SETRANGE overdue -1 x
expect 2 DBSIZE
expect_error 'ERR string exceeds maximum allowed size (proto-max-bulk-len)' SETRANGE overdue 9223372036854775807 x
expect 1 DBSIZE
expect 1 APPEND sentinel x
expect 1 DEL other sentinel sentinel other
expect 0 DBSIZE

echo "Redis $release clocked store probe passed."
PROBE
