module

import Silmaril.Servers.Redis.SetArgv.Thms

namespace Silmaril.Servers.Redis.SetArgv

open ListArgv (ascii)

private def argv (words : List String) : List Bytes := words.map ascii
private def key : Key := [0, 255]
private def member : Bytes := [0, 13, 10, 255]
private def suffix : Bytes := ascii "SCARD \"\"\r\n"
private def store : Data.Store :=
  Data.Store.empty.write [] (some (.memberSet ⟨[[], member], by decide, by decide⟩))
private def binaryStream : Bytes :=
  ascii "*4\r\n$4\r\nsAdD\r\n$2\r\n" ++ key ++ ascii "\r\n$4\r\n" ++ member ++
    ascii "\r\n$0\r\n\r\n" ++ suffix

example : decode (argv ["SINTERCARD", "2", "LIMIT", "", "lImIt", "1", "LIMIT", "0"]) =
    .ok (.sintercard (ascii "LIMIT") [[]] [1, 0]) := by cbv

example : decode (argv ["SUNIONCARD", "2", "k", "k", "LIMIT", "9223372036854775807"]) =
    .ok (.sunioncard (ascii "k") [ascii "k"] [9223372036854775807]) := by cbv

example : decode (argv ["SDIFFCARD", "2", "x"]) = .error .tooFewKeys := by cbv
example : decode (argv ["SINTERCARD", "0", "x"]) = .error (.outOfRange .numKeys) := by cbv
example : decode (argv ["SINTERCARD", "x"]) = .error (.wrongArity .sintercard) := by cbv
example : decode (argv ["SUNIONCARD", "1", "x", "APPROX"]) = .error .syntax := by cbv

example : decode (argv ["SINTERCARD", "1", "x", "LIMIT", "-1", "LIMIT", "0"]) =
    .error (.outOfRange .limit) := by cbv

example : decode (argv ["SINTERCARD", "1", "x"] ++ [ascii "LIMIT" ++ [0, 255], ascii "1"]) =
    .error .syntax := by cbv

example : decode (argv ["SPOP", "x", "00"]) = .error (.invalidInteger .popCount) := by cbv
example : decode (argv ["SPOP", "x", "-1"]) = .error (.outOfRange .popCount) := by cbv
example : decode (argv ["SPOP", "x", "-1", "extra"]) = .error .syntax := by cbv

example : decode (argv ["SRANDMEMBER", "", "-9223372036854775808"]) =
    .error (.outOfRange .randomCount) := by cbv

example : decode (argv ["SRANDMEMBER", "", "-9223372036854775809"]) =
    .error (.invalidInteger .randomCount) := by cbv

example : driveFrameWith store binaryStream [] =
    some (.ok (.executed (.sadd key member [[]]) (.ok (.integer 2)), suffix),
      store.write key (some (.memberSet ⟨[member, []], by decide, by decide⟩))) := by cbv

example : driveFrame store suffix (.ok (.executed (.scard []) (.ok (.integer 2)), [])) store :=
  ⟨[], by cbv⟩

example : driveFrame store (ascii "SMEMBERS \"\"\r\n" ++ suffix)
    (.ok (.executed (.smembers []) (.ok (.array [.bulk [], .bulk member])), suffix)) store :=
  ⟨[[], member], by cbv⟩

example : driveFrame store (ascii "SMEMBERS \"\"\r\n" ++ suffix)
    (.ok (.executed (.smembers []) (.ok (.array [.bulk member, .bulk []])), suffix)) store :=
  ⟨[member, []], by cbv⟩

example : driveFrameWith store (ascii "SMEMBERS \"\"\r\n" ++ suffix) [[], []] = none := by cbv

example : driveFrame store (ascii "SPOP \"\" 1\r\n" ++ suffix)
    (.ok (.executed (.spop [] (some 1)) (.ok (.array [.bulk member])), suffix))
    (store.write [] (some (.memberSet ⟨[[]], by decide, by decide⟩))) :=
  ⟨[member], by cbv⟩

example : driveFrameWith store (ascii "\r\n" ++ suffix) [] =
    some (.ok (.rejected .missingCommand, suffix), store) := by cbv

example : driveFrameWith store (ascii "SPOP \"\" -1\r\n" ++ suffix) [] =
    some (.ok (.rejected (.outOfRange .popCount), suffix), store) := by cbv

private def wrongType : Data.Store := store.setString key member

example : driveFrameWith wrongType
    (ascii "SCARD \"\\x00\\xff\"\r\n" ++ suffix) [] =
    some (.ok (.executed (.scard key) (.error .wrongType), suffix), wrongType) := by cbv

private def shortFrame : Bytes := ascii "*2\r\n$4\r\nSPOP\r\n$2\r\n"
private def badFrame : Bytes := ascii "*1\r\n$-1\r\n" ++ suffix

example : driveFrameWith store shortFrame [] = some (.error (.incomplete, shortFrame), store) := by cbv
example : driveFrameWith store badFrame [] = some (.error (.invalid, badFrame), store) := by cbv

end Silmaril.Servers.Redis.SetArgv
