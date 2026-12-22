/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Tet.Defs
import Tet.Main

/-!
# Solution: Upper Bound `δ_T(T) ≤ 367565074 / 1000000000` on the 3D Translative Packing Density of the Regular Tetrahedron

Exposes the exact `Challenge.lean` definitions (via `Tet.Defs`) and proves:
- `Tet.upper_bound : deltaT ≤ 367565074 / 1000000000`
- `Tet.tet_beats_prior_records`

Zero `sorry`, zero `native_decide`, zero floating-point arithmetic, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`). Does not import `Challenge.lean`.
-/

@[expose] public section

namespace Tet

open scoped ENNReal

/-- Main upper bound `δ_T(T) ≤ 0.367565074`. -/
theorem upper_bound : deltaT ≤ (367565074 : ℝ≥0∞) / 1000000000 :=
  upper_bound_proof

/-- Combined upper bound strictly improving Alexander Pütz (2016, `0.368333384`) and
Dostert et al. (*DCG* 2017, `0.374568355`). -/
theorem tet_beats_prior_records :
    deltaT ≤ (367565074 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (368333384 : ℝ≥0∞) / 1000000000 ∧
    deltaT < (374568355 : ℝ≥0∞) / 1000000000 :=
  tet_beats_prior_records_proof

end Tet
