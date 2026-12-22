/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup

/-!
# Shared Definitions for `Tet` (Verbatim Match to `Challenge.lean`)
-/

@[expose] public section

namespace Tet

open MeasureTheory Filter
open scoped ENNReal Pointwise

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Regular tetrahedron `T ⊂ ℝ³` with vertices `(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)`
(all six pairwise Euclidean edge lengths equal `2√2`). -/
noncomputable def T : Set E :=
  convexHull ℝ { !₂[(1 : ℝ), 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1] }

/-- A set of translation vectors `X ⊆ ℝ³` forms a translative packing of `T` if the translates
`x + interior T` (`x ∈ X`) are pairwise disjoint (boundary contact is permitted). -/
def Packing (X : Set E) : Prop :=
  X.PairwiseDisjoint (fun x => (x + ·) '' interior T)

/-- Upper translative packing density of `X + T` measured via outer Lebesgue volume in
Euclidean balls `Metric.ball 0 R` as `R → ∞`. -/
noncomputable def upperDensity (X : Set E) : ℝ≥0∞ :=
  limsup (fun R : ℝ =>
    volume ((X + T) ∩ Metric.ball (0 : E) R) /
    volume (Metric.ball (0 : E) R)) atTop

/-- Supremum translative packing density `δ_T(T)` of the regular tetrahedron in `ℝ³`
(origin-centered Euclidean-ball convention; yields the same supremum over all packings as
moving-center balls). -/
noncomputable def deltaT : ℝ≥0∞ :=
  ⨆ X : Set E, ⨆ _ : Packing X, upperDensity X

end Tet
