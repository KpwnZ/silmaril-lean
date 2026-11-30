module

public import Silmaril.Languages.Python.Core.Closure.Iterator.Defs

public section

namespace Silmaril.Languages.Python.Core.Closure.Iterator

theorem acquire_live {heap : Heap} {identity : CellId} {items : Elements}
    (live : remaining? heap identity = some items) :
    acquire heap (.tupleIterator identity) = .ok (.reuse identity) := by
  simp [acquire, live]

theorem bindNext_live {heap : Heap} {identity : CellId} {items : Elements}
    (live : remaining? heap identity = some items) :
    bindNext heap (.tupleIterator identity) = .ok (.boundIteratorNext identity) := by
  simp [bindNext, live]

theorem prepareBoundNext_nullary (heap : Heap) (identity : CellId) :
    prepareBoundNext heap identity [] = advance heap (.tupleIterator identity) := rfl

theorem advance_live {heap : Heap} {identity : CellId} {first : Core.Module.TupleDispatch.Element}
    {rest : Elements} (live : remaining? heap identity = some (first :: rest)) :
    advance heap (.tupleIterator identity) = .ok (.advance identity first rest) := by
  simp [advance, live]

theorem advance_exhausted {heap : Heap} {identity : CellId}
    (live : remaining? heap identity = some []) :
    advance heap (.tupleIterator identity) = .error (.defined (.raisedInstance (.empty .stopIteration))) := by
  simp [advance, live]

end Silmaril.Languages.Python.Core.Closure.Iterator
