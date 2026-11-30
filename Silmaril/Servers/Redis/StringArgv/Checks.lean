module

import Silmaril.Servers.Redis.StringArgv.Thms
import all Silmaril.Servers.Redis.Data.Strings.Defs

namespace Silmaril.Servers.Redis.StringArgv

private def bytes (text : String) : Bytes := text.toUTF8.data.toList
private def bin : Bytes := [0, 0xff, 0x0d, 0x0a]
private def suffix : Bytes := bytes "DECR k\r\n"
private def initial : Data.Store := Data.Store.empty.write (bytes "list") (some (.list bin []))

example : decode [bytes "mSeTnX", bin, [], [], bin, bin, [1]] =
    .ok (.msetnx bin [] [([], bin), (bin, [1])]) := by cbv

example : decode [bytes "mSeTnX", bin, [], []] = .error (.wrongArity .msetnx) := by cbv

example : decode [bytes "sEt", [], bin, bytes "GeT", bytes "IfEq", bytes "GET"] =
    .ok (.set [] bin (.get (some (.ifeq (bytes "GET"))))) := by cbv

example : decode [bytes "SET", [], bin, bytes "IFNE", bin, bytes "get"] =
    .ok (.set [] bin (.get (some (.ifne bin)))) := by cbv

example : decode [bytes "SET", [], bin, bytes "IFEQ", bytes "GET"] =
    .ok (.set [] bin (.condition (.ifeq (bytes "GET")))) := by cbv

example : decode [bytes "SET", [], bin, bytes "GET" ++ [0, 0xff]] = .error .setOptions := by cbv

example : decode [bytes "SET", [], bin, bytes "NX", bytes "XX"] = .error .setOptions := by cbv

example : decode [bytes "SET", [], bin, bytes "GET", bytes "GET"] = .error .setOptions := by cbv

example : decode [bytes "SET", [], bin] = .error .plainSet := by cbv

example : decode [bytes "GETEX", [], bytes "PERSIST"] = .error .getexOptions := by cbv

example : driveFrame initial (bytes "INCRBY list +1\r\n" ++ suffix) =
    (.ok (.executed (.incrby (bytes "list") (bytes "+1")) (.error .invalidInteger), suffix),
      initial) := by cbv

set_option maxRecDepth 4096 in
example : driveFrame initial (bytes "DECRBY list -9223372036854775808\r\n" ++ suffix) =
    (.ok (.executed (.decrby (bytes "list") (bytes "-9223372036854775808"))
      (.error .decrementOverflow), suffix), initial) := by cbv

example : driveFrame initial (bytes "SUBSTR list 0 1 extra\r\n" ++ suffix) =
    (.ok (.rejected (.wrongArity .substr), suffix), initial) := by cbv

private def binarySet : Bytes := bytes "*4\r\n$3\r\nSET\r\n$0\r\n\r\n$4\r\n" ++ bin ++
    bytes "\r\n$3\r\nGET\r\n"

example : driveFrame initial (binarySet ++ suffix) =
    (.ok (.executed (.set [] bin (.get none)) (.ok .null), suffix), initial.setString [] bin) := by cbv

example : driveFrame initial (bytes " \r\n" ++ suffix) =
    (.ok (.rejected .missingCommand, suffix), initial) := by cbv

example : driveFrame initial (bytes "*2\r\n$6\r\nGETDEL\r\n$1\r\n") =
    (.error (.incomplete, bytes "*2\r\n$6\r\nGETDEL\r\n$1\r\n"), initial) := by cbv

example : driveFrame initial (bytes "SET \"oops\r\n" ++ suffix) =
    (.error (.invalid, bytes "SET \"oops\r\n" ++ suffix), initial) := by cbv

end Silmaril.Servers.Redis.StringArgv
