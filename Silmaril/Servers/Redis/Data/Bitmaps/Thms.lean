module

public import Silmaril.Servers.Redis.Data.Bitmaps.Defs

public section

namespace Silmaril.Servers.Redis.Data.Bitmaps

theorem error_preserves_store {limits : Limits} {store next : Store} {command : Command}
    {reason : Error} (h : step limits store command = (.error reason, next)) : next = store := by
  unfold step at h
  split at h <;> simp_all

end Silmaril.Servers.Redis.Data.Bitmaps
