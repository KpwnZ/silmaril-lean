module

public import Silmaril.Servers.Redis.Data.Arrays.Defs

public section

namespace Silmaril.Servers.Redis.Data.Arrays

theorem error_preserves_store {store next : Store} {command : Command} {reason : Error}
    (h : step store command = (.error reason, next)) : next = store := by
  unfold step at h
  split at h <;> simp_all

end Silmaril.Servers.Redis.Data.Arrays

end
