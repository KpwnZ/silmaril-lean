module

import Silmaril.Servers.Redis.HashArgv.Thms
import all Silmaril.Servers.Redis.Data.Hash.Defs

namespace Silmaril.Servers.Redis.HashArgv

open ListArgv (ascii)

private def argv (words : List String) : List Bytes := words.map ascii
private def key : Key := [0, 255]
private def value : Bytes := [0, 13, 10, 255]
private def suffix : Bytes := [0, 255, 0x2a, 0x31]

example : decode [ascii "HsEt", key, [], value, ascii "f", []] =
    .ok (.inl (.hset key ([], value) [(ascii "f", [])])) := by cbv
example : decode (argv ["HMSET", "k", "f", "v", "extra"]) = .error (.wrongArity .hmset) := by cbv
example : decode (argv ["HGET", "k", "f", "extra"]) = .error (.wrongArity .hget) := by cbv

example : decode (argv ["HGETDEL", "k", "FiElDs", "2", "f", "f"]) =
    .ok (.inr (.hgetdel (ascii "k") (ascii "f") [ascii "f"])) := by cbv
example : decode (argv ["HGETDEL", "k", "FIELDS", "0"]) = .error (.wrongArity .hgetdel) := by cbv
example : decode (argv ["HGETDEL", "k", "OTHER", "0", "f"]) = .error (.expectedFields .hgetdel) := by cbv
example : decode (argv ["HGETDEL", "k", "FIELDS", "01", "f"]) = .error (.invalidCount .hgetdel) := by cbv
example : decode (argv ["HGETDEL", "k", "FIELDS", "9223372036854775807", "f"]) =
    .error (.countMismatch .hgetdel) := by cbv

example : decode (argv ["HSETEX", "k", "kEePtTl", "fIeLdS", "2", "FNX", "FIELDS", "EX", "", "fXx"]) =
    .ok (.inr (.hsetex (ascii "k") .fxx true (ascii "FNX", ascii "FIELDS") [(ascii "EX", [])])) := by cbv
example : decode (argv ["HSETEX", "k", "FIELDS", "2147483648", "f", "v"]) =
    .error (.invalidCount .hsetex) := by cbv
example : decode (argv ["HSETEX", "k", "FIELDS", "2147483647", "f", "v"]) =
    .error (.countMismatch .hsetex) := by cbv
example : decode (argv ["HSETEX", "k", "FNX", "FIELDS", "1", "f", "v", "FXX"]) =
    .error .duplicateCondition := by cbv
example : decode (argv ["HSETEX", "k", "KEEPTTL", "FIELDS", "1", "f", "v", "KEEPTTL"]) =
    .error .duplicateKeepTTL := by cbv
example : decode (argv ["HSETEX", "k", "FIELDS", "1", "f", "v", "FIELDS", "1", "g", "v"]) =
    .error .duplicateFields := by cbv
example : decode (argv ["HSETEX", "k", "FIELDS", "2", "f", "v", "g"]) =
    .error (.countMismatch .hsetex) := by cbv
example : decode (argv ["HSETEX", "k", "FIELDS", "1", "f", "v", "g"]) =
    .error (.unknownOption (ascii "g")) := by cbv
example : decode (argv ["HSETEX", "k", "FIELDS", "1", "f", "v", "PX", "100"]) =
    .error (.unsupportedForm .hsetex) := by cbv
example : decode (argv ["HGETEX", "k", "FIELDS", "1", "f"]) =
    .ok (.inr (.hgetex (ascii "k") (ascii "f") [])) := by cbv
example : decode (argv ["HSETEX", "k"] ++ [ascii "FNX" ++ [0, 255]] ++ argv ["FIELDS", "1", "f", "v"]) =
    .error (.unknownOption (ascii "FNX" ++ [0, 255])) := by cbv

private def bulkHset : Bytes :=
  ascii "*4\r\n$4\r\nhSeT\r\n$2\r\n" ++ key ++ ascii "\r\n$0\r\n\r\n$4\r\n" ++ value ++ ascii "\r\n"

example : driveFrame Data.Store.empty 7 (bulkHset ++ suffix) =
    (.ok (.executed ⟨7, .inl (.hset key ([], value) []), .ok (.exact (.integer 1))⟩, suffix),
      Data.Store.empty.write key (some (.hash ⟨[([], value)], by decide, by decide⟩))) := by cbv

example (initial : Data.Store) : driveFrame initial 8
    (ascii "HSETEX k FIELDS 0 f v\r\n" ++ suffix) =
      (.ok (.rejected (.invalidCount .hsetex), suffix), initial) := by cbv

example (initial : Data.Store) : driveFrame initial 9
    (ascii "HSCAN k 0\n" ++ suffix) =
      (.ok (.rejected .unsupportedCommand, suffix), initial) := by cbv

example (initial : Data.Store) : driveFrame initial 10 (ascii "\n" ++ suffix) =
    (.ok (.rejected .missingCommand, suffix), initial) := by cbv

example (initial : Data.Store) : driveFrame initial 11 (ascii "*2\r\n$4\r\nHGET\r\n$3\r\nx") =
    (.error (.incomplete, ascii "*2\r\n$4\r\nHGET\r\n$3\r\nx"), initial) := by cbv

example (initial : Data.Store) : driveFrame initial 12 (ascii "*1\r\n+HGET\r\n" ++ suffix) =
    (.error (.invalid, ascii "*1\r\n+HGET\r\n" ++ suffix), initial) := by cbv

example : driveFrame (Data.Store.empty.setString key value) 13
    (ascii "*3\r\n$4\r\nHGET\r\n$2\r\n" ++ key ++ ascii "\r\n$0\r\n\r\n" ++ suffix) =
      (.ok (.executed ⟨13, .inl (.hget key []), .error .wrongType⟩, suffix),
        Data.Store.empty.setString key value) := by cbv

example : (do
    let (rejected, unchanged) := driveFrame Data.Store.empty 14
      (ascii "HSETEX k FIELDS 0 f v\r\n" ++ bulkHset)
    let (_, rest) ← rejected
    return (driveFrame unchanged 15 rest).1) =
      .ok (.ok (.executed ⟨15, .inl (.hset key ([], value) []), .ok (.exact (.integer 1))⟩, [])) := by
  cbv

end Silmaril.Servers.Redis.HashArgv
