import Transpiler.Names
import Transpiler.Term
import Transpiler.Translate
import Transpiler.Encode
import Transpiler.Lemmas
import Transpiler.Component
import Transpiler.Quote
import Transpiler.Registry
import Transpiler.Reify
import Transpiler.Tactic
import Transpiler.Command
import Transpiler.Validated

/-!
# Lean-to-Swift Transpiler

In this file, we re-export the full transpiler pipeline from Lean definitions to certified Swift components.
The pipeline enforces one core rule ("no proof, no Swift"): every derived Swift function must pass a kernel-checked validation theorem under `Swift.Interpreter` before `Transpiler.Component` emits Swift code.

Pipeline stages:
- `Transpiler.Names`, `Transpiler.Term`, and `Transpiler.Reify`: check Swift names and reify the transpilable Lean subset into an intermediate representation.
- `Transpiler.Translate` and `Transpiler.Quote`: translate intermediate terms into `Swift.Syntax` and quote syntax values into Lean kernel expressions.
- `Transpiler.Encode`, `Transpiler.Lemmas`, and `Transpiler.Tactic`: encode Lean values into `Swift.Value` and prove `swift_validation` theorems automatically.
- `Transpiler.Component`, `Transpiler.Registry`, `Transpiler.Command`, and `Transpiler.Validated`: bundle certified components, track derived components across modules, and verify that derived models omit no functions or axioms.
-/
