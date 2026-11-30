module

public import Silmaril.Compiler.C.PureSpec.Thms
public import Silmaril.Compiler.C.PureSpec.Sqlite.Generated
import Silmaril.Proofs.Compiler.C.PureSpec.Sqlite

public section

namespace Silmaril.Compiler.C.PureSpec.Sqlite

theorem threadsafe_checked : sqlite3_threadsafeContract.Checked sqlite3_threadsafeBody :=
  Proofs.Compiler.C.PureSpec.Sqlite.threadsafe_checked

theorem julian_checked : validJulianDayContract.Checked validJulianDayBody :=
  Proofs.Compiler.C.PureSpec.Sqlite.julian_checked

theorem abs_checked : sqlite3AbsInt32Contract.Checked sqlite3AbsInt32Body :=
  Proofs.Compiler.C.PureSpec.Sqlite.abs_checked

end Silmaril.Compiler.C.PureSpec.Sqlite
