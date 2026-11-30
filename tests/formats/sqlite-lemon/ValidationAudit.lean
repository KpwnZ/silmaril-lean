module

import Silmaril.Machine.CBackend.Lir.Bag.Checks
import Silmaril.Machine.CBackend.Lir.Bag.Thms
import Silmaril.Machine.Lemon.Compilation.Driver.Thms
import Silmaril.Machine.Lemon.Compilation.Validation.Thms
import Silmaril.Machine.Lemon.Grammar.Thms
import Silmaril.Machine.SQLite.Parser.Lemon.Thms
import Silmaril.Machine.SQLite.Parser.Lemon.Validation.Thms

open Silmaril.Machine.Lemon.Compilation
open Silmaril.Machine.SQLite.Parser.Lemon

#check ValidCompilation
#check ValidStandaloneCompilation
#check null_free_not_admitted

#print axioms Silmaril.Machine.Lir.Bag.MethodContract.onlyReturns
#print axioms Grammar.Outcome.transport
#print axioms Grammar.Feed.toFixedInline
#print axioms AssemblyBag.Contract.method
#print axioms Validation.sound
#print axioms AssemblyBag.Contract.toValidCompilation
#print axioms Driver.runs
#print axioms Semantics.grammar_artifact_independent
#print axioms StandaloneValidation.sound
#print axioms InlineSyntax.source_accepted_of_runs
#print axioms InlineSyntax.grammar_of_runs
