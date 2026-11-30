#!/usr/bin/env bash
set -euo pipefail

here=$(dirname "$0")
read -r image platform release < <(python3 -c '
import json, sys
with open(sys.argv[1]) as source:
    ref = json.load(source)
print(ref["runtime"]["image"], ref["runtime"]["platform"], ref["release"])
' "$here/reference.json")

docker run --rm -i --network host --platform "$platform" --entrypoint sh "$image" -s -- "$release" <<'PROBE'
set -eu
release=$1
case "$(redis-server --version)" in
    *" v=$release "*) ;;
    *) echo "Unexpected redis-server version" >&2; exit 1 ;;
esac

dir=$(mktemp -d)
cd "$dir"
redis-server --port 0 --unixsocket "$dir/redis.sock" --databases 1 \
    --save "" --appendonly no --enable-debug-command local > server.log 2>&1 &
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
expect -2 PTTL k
expect 0 PERSIST k
expect OK SET k v
expect -1 PTTL k
expect 0 PERSIST k
expect 1 PEXPIRE k 60000
expect 1 PERSIST k
expect -1 PTTL k
expect 1 PEXPIRE k 0
expect -2 PTTL k
expect 0 PEXPIREAT k -1

# The outer execution unit gives every inner command the same snapshot.
expect '750
1
-2' EVAL '
    redis.call("SET", KEYS[1], "v")
    redis.call("PEXPIRE", KEYS[1], "750")
    local ttl = redis.call("PTTL", KEYS[1])
    local now = redis.call("PEXPIRETIME", KEYS[1]) - 750
    local removed = redis.call("PEXPIREAT", KEYS[1], string.format("%.0f", now))
    return {ttl, removed, redis.call("PTTL", KEYS[1])}
' 1 k

numeric='ERR value is not an integer or out of range'
for invalid in +1 -0 01 ' 1' '1 ' '' 9223372036854775808 -9223372036854775809; do
    expect_error "$numeric" PEXPIRE k "$invalid"
done
printf '1\000' | expect_error "$numeric" -x PEXPIREAT k
expect_error "ERR invalid expire time in 'pexpire' command" PEXPIRE k 9223372036854775807
expect OK SET k v
expect 1 PEXPIREAT k 9223372036854775807
expect 1 PEXPIRE k -9223372036854775808
expect -2 PTTL k

expect 1 LPUSH k a
expect 1 PEXPIRE k 60000
expect 2 LPUSH k b
expect b LPOP k
expect 1 PERSIST k
expect 1 PEXPIRE k 60000
expect a LPOP k
expect -2 PTTL k
expect 1 LPUSH k c
expect -1 PTTL k
expect 1 PEXPIRE k 60000
expect OK SET k v
expect 0 PERSIST k
expect 1 DEL k k

# With active expiry disabled, DBSIZE can still count a key past its deadline.
expect OK SET k v
expect 1 PEXPIRE k 1
sleep 0.05
expect 1 DBSIZE
expect OK SET other v
expect 1 DEL k other other k
expect 0 DBSIZE

# Re-enable sampling and poll DBSIZE without looking up the key.
expect OK SET k v
expect 1 PEXPIRE k 1
expect OK DEBUG SET-ACTIVE-EXPIRE 1
for retry in $(seq 100); do
    [ "$(redis DBSIZE)" = 0 ] && break
    sleep 0.05
done
expect 0 DBSIZE
echo "Redis $release lifetime probe passed."
PROBE
