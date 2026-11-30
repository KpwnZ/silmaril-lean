module

public import Silmaril.Servers.Redis.Data.Strings.Defs

public section

namespace Silmaril.Servers.Redis.Data.Strings

theorem error_preserves_store {store next : Store} {command : Command} {reason : Error}
    (h : step store command = (.error reason, next)) : next = store := by
  unfold step at h
  split at h
  · cases h
  · exact (congrArg Prod.snd h).symm

end Silmaril.Servers.Redis.Data.Strings
