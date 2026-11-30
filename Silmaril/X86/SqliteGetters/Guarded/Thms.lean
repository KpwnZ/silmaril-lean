module

public import Silmaril.X86.SqliteGetters.Guarded.Defs
import Silmaril.Proofs.X86.SqliteGetters.Guarded

@[expose] public section

namespace Silmaril.X86.SqliteGetters.Guarded

open MemEvent (Event)

theorem eval_sound {body : Body} {anchor : Word} {m t : MState} {events : List Event}
    {path : Path} {maxReads : Nat} (loaded : Ext.Loaded m.memory anchor body.bytes)
    (checked : path.check maxReads body = true) (success : path.eval anchor m = some (t, events)) :
    Returns body anchor path.length m t events :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.evalSound loaded checked success

end Silmaril.X86.SqliteGetters.Guarded
