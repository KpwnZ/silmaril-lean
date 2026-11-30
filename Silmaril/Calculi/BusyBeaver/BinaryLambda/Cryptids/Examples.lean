module

import Silmaril.Calculi.BusyBeaver.BinaryLambda.Cryptids.Defs
meta import Silmaril.Calculi.BusyBeaver.BinaryLambda.Cryptids.Defs
meta import Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Cryptids

#guard term74Bits.length == 74
#guard term74.map encode == some (term74Bits.toList.map (· == '1'))
#guard term74.any (fun t => decide (Closed t))

-- The wiki labels this entry 179; its displayed term has 186 bits.
#guard term179Bits.length == 186
#guard term179.map encode == some (term179Bits.toList.map (· == '1'))
#guard term179.any (fun t => decide (Closed t))

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Cryptids
