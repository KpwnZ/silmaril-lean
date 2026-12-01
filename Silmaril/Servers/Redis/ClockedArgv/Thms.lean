module

public import Silmaril.Servers.Redis.ClockedArgv.Defs
import Silmaril.Proofs.Servers.Redis.ClockedArgv.Decoder

public section

namespace Silmaril.Servers.Redis.ClockedArgv

open Data (Limits)
open ListArgv (ascii)

theorem decode_iff (limits : Limits) (argv : List Bytes) (request : Data.ClockedStore.Command) :
    decode limits argv = .ok request ↔ Parses limits argv request :=
  Proofs.Servers.Redis.ClockedArgv.decode_iff limits argv request

theorem core_parses {limits : Limits} {argv : List Bytes} {request : Redis.Command}
    (fits : Fits limits argv) (parsed : Syntax.Parses argv request) :
    Parses limits argv (Data.ClockedStore.Command.ofCore request) :=
  Proofs.Servers.Redis.ClockedArgv.core_parses fits parsed

theorem setter_parses {limits : Limits} {setter : Lifetime.Expiry.Setter}
    {word key argument : Bytes} {options : List Bytes}
    (token : foldName word = setter.token) (fits : Fits limits (word :: key :: argument :: options)) :
    Parses limits (word :: key :: argument :: options) (.at key (.setExpiry setter argument options)) :=
  Proofs.Servers.Redis.ClockedArgv.setter_parses token fits

theorem query_parses {limits : Limits} {query : Lifetime.Expiry.Query} {word key : Bytes}
    (token : foldName word = query.token) (fits : Fits limits [word, key]) :
    Parses limits [word, key] (.at key (.query query)) :=
  Proofs.Servers.Redis.ClockedArgv.query_parses token fits

theorem persist_parses {limits : Limits} {word key : Bytes}
    (token : foldName word = ascii "PERSIST") (fits : Fits limits [word, key]) :
    Parses limits [word, key] (.at key .persist) :=
  Proofs.Servers.Redis.ClockedArgv.persist_parses token fits

end Silmaril.Servers.Redis.ClockedArgv

end
