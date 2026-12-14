# Changes to the openai/math files

The files under `OAI/` are the import closure of `OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic`, `OAI.NumberTheory.Transcendence.Arith.Gauge.Basic`, `OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws`, `OAI.NumberTheory.Transcendence.Arith.Place.Value`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical` in openai/math, commit `0a7d702ba75db81ba09de7600adeefcd637588c1` (directory `lean/`, Apache-2.0; see `LICENSE`). openai/math builds them on Lean v4.34.1 with Mathlib `d13f23b7`. This package builds them on Lean v4.35.0-rc2 with Mathlib `065356127b1d`, the earliest toolchain the Palomar registry accepts. The changes below follow Mathlib renames; no statement changes.

| File | Change |
|---|---|
| `NumberTheory/Transcendence/Arith/Place/Defs.lean` | `AddMonoid.fg_of_addGroup_fg` (removed from Mathlib) replaced by `AddGroup.fg_iff_addMonoid_fg.mp inferInstance`, lines 86 and 90 |
| `NumberTheory/Transcendence/Arith/Place/Value.lean` | line 62: `simp [WithZero.exp]` becomes `simp`, since `WithZero.log_exp` is now a simp lemma and unfolding `exp` blocks it |
| `NumberTheory/Transcendence/Schanuel/TensorHeight/FiniteGeneration.lean` | `Submonoid.FG` now unfolds to `IsMulFG`; line 31 destructures through `Submonoid.isMulFG_iff.mp hP` |
| `NumberTheory/Transcendence/Schanuel/TensorHeight/Weights.lean` | `Submonoid.FG` now unfolds to `IsMulFG`; line 110 builds it through `Submonoid.isMulFG_iff.mpr`, line 138 destructures through `Submonoid.isMulFG_iff.mp` |
