/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Tet.Defs
public import Tet.CohnElkies
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tetrahedron Geometry and Cube-to-Ball Cohn–Elkies Reduction for Arbitrary Packings

Establishes:
1. H-representation `mem_T_facet_bounds` and interior containment `strictHPoly_subset_interior_T`.
2. Difference-body separation `tet_diff_exterior` (if `a + int T` and `b + int T` are disjoint,
   then `d = a - b` lies outside the open cuboctahedron `max |d_i| < 2 ∧ ∑ |d_i| < 4`).
3. Exact volume upper bound `volume_T_le : volume T ≤ ENNReal.ofReal (8 / 3)`.
4. Finite cube packing bound + local finiteness + translated-cube-to-ball averaging
   yielding `deltaT_le_of_witness` for arbitrary (possibly uncountable, non-measurable) packings.
-/

@[expose] public section

namespace Tet

open Real MeasureTheory Filter
open scoped ENNReal Pointwise BigOperators

/-- Closed H-polytope defining the regular tetrahedron `T`. -/
def HPoly : Set E :=
  { x : E |
    -x 0 - x 1 - x 2 ≤ 1 ∧
    -x 0 + x 1 + x 2 ≤ 1 ∧
     x 0 - x 1 + x 2 ≤ 1 ∧
     x 0 + x 1 - x 2 ≤ 1 }

/-- Open strict H-polytope contained in `interior T`. -/
def StrictHPoly : Set E :=
  { x : E |
    -x 0 - x 1 - x 2 < 1 ∧
    -x 0 + x 1 + x 2 < 1 ∧
     x 0 - x 1 + x 2 < 1 ∧
     x 0 + x 1 - x 2 < 1 }

lemma convex_HPoly : Convex ℝ HPoly := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hx1, hx2, hx3⟩
  rcases hy with ⟨hy0, hy1, hy2, hy3⟩
  simp only [HPoly, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma T_subset_HPoly : T ⊆ HPoly := by
  unfold T
  refine convexHull_min ?_ convex_HPoly
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp only [HPoly, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    norm_num

lemma mem_T_facet_bounds {x : E} (hx : x ∈ T) :
    -x 0 - x 1 - x 2 ≤ 1 ∧ -x 0 + x 1 + x 2 ≤ 1 ∧ x 0 - x 1 + x 2 ≤ 1 ∧ x 0 + x 1 - x 2 ≤ 1 :=
  T_subset_HPoly hx

lemma mem_T_coord_abs_le_one {x : E} (hx : x ∈ T) (i : Fin 3) : |x i| ≤ 1 := by
  rcases mem_T_facet_bounds hx with ⟨h0, h1, h2, h3⟩
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> rw [abs_le] <;> constructor <;> linarith

lemma isOpen_StrictHPoly : IsOpen StrictHPoly := by
  have hc0 : Continuous (fun x : E => -x 0 - x 1 - x 2) := by
    have p0 : Continuous (fun x : E => x 0) := PiLp.continuous_apply 2 _ 0
    have p1 : Continuous (fun x : E => x 1) := PiLp.continuous_apply 2 _ 1
    have p2 : Continuous (fun x : E => x 2) := PiLp.continuous_apply 2 _ 2
    fun_prop
  have hc1 : Continuous (fun x : E => -x 0 + x 1 + x 2) := by
    have p0 : Continuous (fun x : E => x 0) := PiLp.continuous_apply 2 _ 0
    have p1 : Continuous (fun x : E => x 1) := PiLp.continuous_apply 2 _ 1
    have p2 : Continuous (fun x : E => x 2) := PiLp.continuous_apply 2 _ 2
    fun_prop
  have hc2 : Continuous (fun x : E => x 0 - x 1 + x 2) := by
    have p0 : Continuous (fun x : E => x 0) := PiLp.continuous_apply 2 _ 0
    have p1 : Continuous (fun x : E => x 1) := PiLp.continuous_apply 2 _ 1
    have p2 : Continuous (fun x : E => x 2) := PiLp.continuous_apply 2 _ 2
    fun_prop
  have hc3 : Continuous (fun x : E => x 0 + x 1 - x 2) := by
    have p0 : Continuous (fun x : E => x 0) := PiLp.continuous_apply 2 _ 0
    have p1 : Continuous (fun x : E => x 1) := PiLp.continuous_apply 2 _ 1
    have p2 : Continuous (fun x : E => x 2) := PiLp.continuous_apply 2 _ 2
    fun_prop
  have heq : StrictHPoly =
      {x : E | -x 0 - x 1 - x 2 < 1} ∩
      ({x : E | -x 0 + x 1 + x 2 < 1} ∩
       ({x : E | x 0 - x 1 + x 2 < 1} ∩
        {x : E | x 0 + x 1 - x 2 < 1})) := by
    ext x; simp [StrictHPoly]
  rw [heq]
  exact (isOpen_lt hc0 continuous_const).inter
    ((isOpen_lt hc1 continuous_const).inter
      ((isOpen_lt hc2 continuous_const).inter (isOpen_lt hc3 continuous_const)))

lemma HPoly_subset_T : HPoly ⊆ T := by
  intro x hx
  rcases hx with ⟨h0, h1, h2, h3⟩
  let v0 : E := !₂[(1 : ℝ), 1, 1]
  let v1 : E := !₂[(1 : ℝ), -1, -1]
  let v2 : E := !₂[(-1 : ℝ), 1, -1]
  let v3 : E := !₂[(-1 : ℝ), -1, 1]
  let w0 : ℝ := (1 + x 0 + x 1 + x 2) / 4
  let w1 : ℝ := (1 + x 0 - x 1 - x 2) / 4
  let w2 : ℝ := (1 - x 0 + x 1 - x 2) / 4
  let w3 : ℝ := (1 - x 0 - x 1 + x 2) / 4
  have hv0 : v0 ∈ T := subset_convexHull ℝ _ (by simp [v0])
  have hv1 : v1 ∈ T := subset_convexHull ℝ _ (by simp [v1])
  have hv2 : v2 ∈ T := subset_convexHull ℝ _ (by simp [v2])
  have hv3 : v3 ∈ T := subset_convexHull ℝ _ (by simp [v3])
  have hconv : Convex ℝ T := convex_convexHull ℝ _
  have hw0 : 0 ≤ w0 := by dsimp [w0]; linarith
  have hw1 : 0 ≤ w1 := by dsimp [w1]; linarith
  have hw2 : 0 ≤ w2 := by dsimp [w2]; linarith
  have hw3 : 0 ≤ w3 := by dsimp [w3]; linarith
  have h01 : w0 • v0 + w1 • v1 ∈ (w0 + w1) • T := by
    by_cases h : w0 + w1 = 0
    · have hw0' : w0 = 0 := by linarith
      have hw1' : w1 = 0 := by linarith
      simp [hw0', hw1']
      exact ⟨v0, hv0, by simp⟩
    · have hpos : 0 < w0 + w1 := lt_of_le_of_ne (by linarith) (Ne.symm h)
      refine ⟨(w0 / (w0 + w1)) • v0 + (w1 / (w0 + w1)) • v1, ?_, ?_⟩
      · exact hconv hv0 hv1 (by positivity) (by positivity) (by field_simp [ne_of_gt hpos])
      · simp only [smul_add, smul_smul]
        congr 1 <;> congr 1 <;> field_simp [ne_of_gt hpos]
  -- Simpler: use Finset.centerMass_mem_convexHull directly!
  let s : Finset (Fin 4) := Finset.univ
  let w : Fin 4 → ℝ := ![w0, w1, w2, w3]
  let v : Fin 4 → E := ![v0, v1, v2, v3]
  have hw_nn : ∀ i ∈ s, 0 ≤ w i := by
    intro i _; fin_cases i <;> simpa [w]
  have hw_sum : ∑ i ∈ s, w i = 1 := by
    simp [s, w, Fin.sum_univ_four, w0, w1, w2, w3]; ring
  have hv_mem : ∀ i ∈ s, v i ∈ T := by
    intro i _; fin_cases i <;> simpa [v]
  have hmem := hconv.sum_mem hw_nn hw_sum hv_mem
  have hEq : ∑ i ∈ s, w i • v i = x := by
    ext i
    simp only [s, Fin.sum_univ_four, w, v, v0, v1, v2, v3, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    fin_cases i <;> simp [w0, w1, w2, w3] <;> ring
  rwa [hEq] at hmem

lemma strictHPoly_subset_interior_T : StrictHPoly ⊆ interior T := by
  refine interior_maximal ?_ isOpen_StrictHPoly
  intro x hx
  apply HPoly_subset_T
  rcases hx with ⟨h0, h1, h2, h3⟩
  exact ⟨h0.le, h1.le, h2.le, h3.le⟩

/-- Separation lemma: if `(a + interior T)` and `(b + interior T)` are disjoint,
then `d = a - b` lies outside the open cuboctahedron `{max |d_i| < 2, ∑ |d_i| < 4}`. -/
lemma tet_diff_exterior {a b : E}
    (hdisj : Disjoint ((a + ·) '' interior T) ((b + ·) '' interior T)) :
    2 ≤ |a 0 - b 0| ∨ 2 ≤ |a 1 - b 1| ∨ 2 ≤ |a 2 - b 2| ∨
    4 ≤ |a 0 - b 0| + |a 1 - b 1| + |a 2 - b 2| := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1, h2, hsum⟩
  let d0 : ℝ := a 0 - b 0
  let d1 : ℝ := a 1 - b 1
  let d2 : ℝ := a 2 - b 2
  let a0 : ℝ := |-d0 - d1 - d2| / 2
  let a1 : ℝ := |-d0 + d1 + d2| / 2
  let a2 : ℝ := |d0 - d1 + d2| / 2
  let a3 : ℝ := |d0 + d1 - d2| / 2
  have hS : a0 + a1 + a2 + a3 < 4 := by
    -- Check all 16 sign combinations of the 4 absolute values!
    dsimp only [a0, a1, a2, a3]
    have hb0 : -2 < d0 ∧ d0 < 2 := abs_lt.mp h0
    have hb1 : -2 < d1 ∧ d1 < 2 := abs_lt.mp h1
    have hb2 : -2 < d2 ∧ d2 < 2 := abs_lt.mp h2
    have h8 : ∀ s0 s1 s2 : ℝ, (s0 = 1 ∨ s0 = -1) → (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
        s0 * d0 + s1 * d1 + s2 * d2 < 4 := by
      intro s0 s1 s2 hs0 hs1 hs2
      have t0 : s0 * d0 ≤ |d0| := by rcases hs0 with rfl | rfl <;> [simpa using le_abs_self d0; simpa using neg_le_abs d0]
      have t1 : s1 * d1 ≤ |d1| := by rcases hs1 with rfl | rfl <;> [simpa using le_abs_self d1; simpa using neg_le_abs d1]
      have t2 : s2 * d2 ≤ |d2| := by rcases hs2 with rfl | rfl <;> [simpa using le_abs_self d2; simpa using neg_le_abs d2]
      linarith
    rcases le_total 0 (-d0 - d1 - d2) with p0 | p0 <;>
    rcases le_total 0 (-d0 + d1 + d2) with p1 | p1 <;>
    rcases le_total 0 (d0 - d1 + d2) with p2 | p2 <;>
    rcases le_total 0 (d0 + d1 - d2) with p3 | p3 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, p0, p1, p2, p3] <;>
    linarith [h8 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl),
              h8 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl),
              h8 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl),
              h8 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl),
              h8 (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl),
              h8 (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl),
              h8 (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl),
              h8 (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]
  let c : E := !₂[(-a2 - a3 + a0 + a1) / 4, (-a1 - a3 + a0 + a2) / 4, (-a1 - a2 + a0 + a3) / 4]
  let d : E := a - b
  let u : E := c - (1 / 2 : ℝ) • d
  let v : E := c + (1 / 2 : ℝ) • d
  have hu : u ∈ StrictHPoly := by
    simp only [StrictHPoly, Set.mem_ofPred_eq, u, c, d, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have ha0 : (-d0 - d1 - d2) / 2 ≤ a0 ∧ -((-d0 - d1 - d2) / 2) ≤ a0 := by
      dsimp [a0]; constructor <;> [linarith [le_abs_self (-d0 - d1 - d2)]; linarith [neg_le_abs (-d0 - d1 - d2)]]
    have ha1 : (-d0 + d1 + d2) / 2 ≤ a1 ∧ -((-d0 + d1 + d2) / 2) ≤ a1 := by
      dsimp [a1]; constructor <;> [linarith [le_abs_self (-d0 + d1 + d2)]; linarith [neg_le_abs (-d0 + d1 + d2)]]
    have ha2 : (d0 - d1 + d2) / 2 ≤ a2 ∧ -((d0 - d1 + d2) / 2) ≤ a2 := by
      dsimp [a2]; constructor <;> [linarith [le_abs_self (d0 - d1 + d2)]; linarith [neg_le_abs (d0 - d1 + d2)]]
    have ha3 : (d0 + d1 - d2) / 2 ≤ a3 ∧ -((d0 + d1 - d2) / 2) ≤ a3 := by
      dsimp [a3]; constructor <;> [linarith [le_abs_self (d0 + d1 - d2)]; linarith [neg_le_abs (d0 + d1 - d2)]]
    exact ⟨by dsimp [d0, d1, d2] at ha0; linarith,
           by dsimp [d0, d1, d2] at ha1; linarith,
           by dsimp [d0, d1, d2] at ha2; linarith,
           by dsimp [d0, d1, d2] at ha3; linarith⟩
  have hv : v ∈ StrictHPoly := by
    simp only [StrictHPoly, Set.mem_ofPred_eq, v, c, d, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have ha0 : (-d0 - d1 - d2) / 2 ≤ a0 ∧ -((-d0 - d1 - d2) / 2) ≤ a0 := by
      dsimp [a0]; constructor <;> [linarith [le_abs_self (-d0 - d1 - d2)]; linarith [neg_le_abs (-d0 - d1 - d2)]]
    have ha1 : (-d0 + d1 + d2) / 2 ≤ a1 ∧ -((-d0 + d1 + d2) / 2) ≤ a1 := by
      dsimp [a1]; constructor <;> [linarith [le_abs_self (-d0 + d1 + d2)]; linarith [neg_le_abs (-d0 + d1 + d2)]]
    have ha2 : (d0 - d1 + d2) / 2 ≤ a2 ∧ -((d0 - d1 + d2) / 2) ≤ a2 := by
      dsimp [a2]; constructor <;> [linarith [le_abs_self (d0 - d1 + d2)]; linarith [neg_le_abs (d0 - d1 + d2)]]
    have ha3 : (d0 + d1 - d2) / 2 ≤ a3 ∧ -((d0 + d1 - d2) / 2) ≤ a3 := by
      dsimp [a3]; constructor <;> [linarith [le_abs_self (d0 + d1 - d2)]; linarith [neg_le_abs (d0 + d1 - d2)]]
    exact ⟨by dsimp [d0, d1, d2] at ha0; linarith,
           by dsimp [d0, d1, d2] at ha1; linarith,
           by dsimp [d0, d1, d2] at ha2; linarith,
           by dsimp [d0, d1, d2] at ha3; linarith⟩
  have hmeet : a + u = b + v := by
    ext i
    simp only [u, v, d, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hmemA : a + u ∈ (a + ·) '' interior T := ⟨u, strictHPoly_subset_interior_T hu, rfl⟩
  have hmemB : a + u ∈ (b + ·) '' interior T := ⟨v, strictHPoly_subset_interior_T hv, hmeet.symm⟩
  exact Set.disjoint_left.mp hdisj hmemA hmemB

/-- Volume of the standard corner simplex `{u ∈ (0,2)^3 | u0 + u1 + u2 < 2}` is `4 / 3`. -/
lemma volume_stdCorner :
    volume ({p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 2}) =
      ENNReal.ofReal (4 / 3) := by
  let S : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 2}
  have hS_open : IsOpen S := by
    have heq : S = {p : ℝ × ℝ × ℝ | 0 < p.1} ∩ ({p | 0 < p.2.1} ∩ ({p | 0 < p.2.2} ∩ {p | p.1 + p.2.1 + p.2.2 < 2})) := by
      ext p; simp [S]
    rw [heq]
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
          (isOpen_lt (by fun_prop) continuous_const)))
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  -- Compute via lintegral_indicator + lintegral_prod!
  have hvol : volume S = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y, z) := by
    rw [← lintegral_indicator_one hS_meas]
    change ∫⁻ p : ℝ × (ℝ × ℝ), S.indicator (fun _ => 1) p ∂(volume.prod (volume.prod volume)) = _
    rw [lintegral_prod _ (measurable_const.indicator hS_meas).aemeasurable]
    congr 1; ext x
    have hm : Measurable (fun p : ℝ × ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, p)) :=
      (measurable_const.indicator hS_meas).comp (measurable_const.prodMk measurable_id)
    exact lintegral_prod (fun p : ℝ × ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, p)) hm.aemeasurable
  rw [hvol]
  -- Inner z-integral for fixed x, y:
  have hz : ∀ x y : ℝ,
      (∫⁻ z : ℝ, S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y, z)) =
      if 0 < x ∧ 0 < y ∧ x + y < 2 then ENNReal.ofReal (2 - x - y) else 0 := by
    intro x y
    split_ifs with hxy
    · have heq : (fun z : ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y, z)) =
          (Set.Ioo (0 : ℝ) (2 - x - y)).indicator (fun _ => 1) := by
        ext z
        by_cases hz : z ∈ Set.Ioo (0 : ℝ) (2 - x - y)
        · have hmem : (x, y, z) ∈ S := ⟨hxy.1, hxy.2.1, hz.1, by linarith [hz.2]⟩
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hz]
        · have hnmem : (x, y, z) ∉ S := fun hm => hz ⟨hm.2.2.1, by linarith [hm.2.2.2]⟩
          simp [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hz]
      rw [heq]
      change ∫⁻ z : ℝ, (Set.Ioo (0 : ℝ) (2 - x - y)).indicator 1 z = _
      rw [lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo, sub_zero]
    · have heq : (fun z : ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y, z)) = 0 := by
        ext z
        have hnmem : (x, y, z) ∉ S := fun hm => hxy ⟨hm.1, hm.2.1, by linarith [hm.2.2.1, hm.2.2.2]⟩
        simp [Set.indicator_of_notMem hnmem]
      rw [heq]; exact lintegral_zero
  simp_rw [hz]
  -- Middle y-integral for fixed x:
  have hy : ∀ x : ℝ,
      (∫⁻ y : ℝ, if 0 < x ∧ 0 < y ∧ x + y < 2 then ENNReal.ofReal (2 - x - y) else 0) =
      if 0 < x ∧ x < 2 then ENNReal.ofReal ((2 - x) ^ 2 / 2) else 0 := by
    intro x
    split_ifs with hx
    · have heq : (fun y : ℝ => if 0 < x ∧ 0 < y ∧ x + y < 2 then ENNReal.ofReal (2 - x - y) else 0) =
          (Set.Ioo (0 : ℝ) (2 - x)).indicator (fun y => ENNReal.ofReal (2 - x - y)) := by
        ext y
        by_cases hy : y ∈ Set.Ioo (0 : ℝ) (2 - x)
        · simp [Set.indicator_of_mem hy, hx.1, hy.1, show x + y < 2 by linarith [hy.2]]
        · have hnot : ¬ (0 < x ∧ 0 < y ∧ x + y < 2) := fun h => hy ⟨h.2.1, by linarith⟩
          simp [Set.indicator_of_notMem hy, hnot]
      rw [heq, lintegral_indicator measurableSet_Ioo]
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 - x),
            HasDerivAt (fun y => -((2 - x - y) ^ 2 / 2)) (2 - x - t) t := by
          intro t _
          have h1 : HasDerivAt (fun y : ℝ => 2 - x - y) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub (2 - x)
          have h2 := ((h1.pow 2).div_const 2).neg
          refine h2.congr_deriv ?_; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
        ring
      · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy; show (0 : ℝ) ≤ 2 - x - y; linarith [hy.2]
    · have heq : (fun y : ℝ => if 0 < x ∧ 0 < y ∧ x + y < 2 then ENNReal.ofReal (2 - x - y) else 0) = 0 := by
        ext y
        have hnot : ¬ (0 < x ∧ 0 < y ∧ x + y < 2) := fun h => hx ⟨h.1, by linarith⟩
        simp [hnot]
      rw [heq]; exact lintegral_zero
  simp_rw [hy]
  -- Outer x-integral:
  have heq : (fun x : ℝ => if 0 < x ∧ x < 2 then ENNReal.ofReal ((2 - x) ^ 2 / 2) else 0) =
      (Set.Ioo (0 : ℝ) 2).indicator (fun x => ENNReal.ofReal ((2 - x) ^ 2 / 2)) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 2
    · simp [hx.1, hx.2]
    · have hnot : ¬ (0 < x ∧ x < 2) := fun h => hx h
      simp [hnot]
  rw [heq, lintegral_indicator measurableSet_Ioo]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt (fun x => -((2 - x) ^ 3 / 6)) ((2 - t) ^ 2 / 2) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => 2 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (2 : ℝ)
      have h2 := ((h1.pow 3).div_const 6).neg
      refine h2.congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    norm_num
  · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _; positivity

/-- Volume of `T` is at most `8 / 3` (actually exact equality `8 / 3`). -/
lemma volume_T_le : volume T ≤ ENNReal.ofReal (8 / 3) := by
  -- Map `E = EuclideanSpace ℝ (Fin 3)` measure-preservingly to `ℝ × ℝ × ℝ`!
  let toProd : E → ℝ × ℝ × ℝ := fun x => (x 0, x 1, x 2)
  have hmp_toFin : MeasurePreserving (WithLp.ofLp : E → (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hmp_finToProd : MeasurePreserving (fun f : Fin 3 → ℝ => (f 0, f 1, f 2)) volume volume := by
    let e1 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × (Fin 1 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    let e3 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have mp1 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have mp2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    have mp3 := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have mp23 : MeasurePreserving (fun g : Fin 2 → ℝ => (g 0, g 1)) volume (volume.prod volume) := by
      have := (MeasurePreserving.id (volume : Measure ℝ)).prod mp3
      have hcomp := this.comp mp2
      exact hcomp.congr (by fun_prop) (Filter.Eventually.of_forall fun _ => rfl)
    have hcomp := ((MeasurePreserving.id (volume : Measure ℝ)).prod mp23).comp mp1
    exact hcomp.congr (by fun_prop) (Filter.Eventually.of_forall fun _ => rfl)
  have hmp : MeasurePreserving toProd volume volume := hmp_finToProd.comp hmp_toFin
  have hbij : Function.Bijective toProd := by
    constructor
    · intro x y h
      ext i
      have h0 : x 0 = y 0 := congr_arg Prod.fst h
      have h1 : x 1 = y 1 := congr_arg (Prod.fst ∘ Prod.snd) h
      have h2 : x 2 = y 2 := congr_arg (Prod.snd ∘ Prod.snd) h
      fin_cases i <;> assumption
    · intro ⟨a, b, c⟩
      exact ⟨!₂[a, b, c], by simp [toProd]⟩
  -- Define cube C = [-1,1]^3 and 4 disjoint open corner simplices S0, S1, S2, S3 ⊆ C \ toProd '' T!
  let C : Set (ℝ × ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)
  let S0 : Set (ℝ × ℝ × ℝ) := {p | -1 < p.1 ∧ p.1 < 1 ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ -1 < p.2.2 ∧ p.2.2 < 1 ∧ -p.1 - p.2.1 - p.2.2 > 1}
  let S1 : Set (ℝ × ℝ × ℝ) := {p | -1 < p.1 ∧ p.1 < 1 ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ -1 < p.2.2 ∧ p.2.2 < 1 ∧ -p.1 + p.2.1 + p.2.2 > 1}
  let S2 : Set (ℝ × ℝ × ℝ) := {p | -1 < p.1 ∧ p.1 < 1 ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ -1 < p.2.2 ∧ p.2.2 < 1 ∧ p.1 - p.2.1 + p.2.2 > 1}
  let S3 : Set (ℝ × ℝ × ℝ) := {p | -1 < p.1 ∧ p.1 < 1 ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ -1 < p.2.2 ∧ p.2.2 < 1 ∧ p.1 + p.2.1 - p.2.2 > 1}
  let Sstd : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 2}
  have hmp_corner : ∀ (s1 s2 s3 : ℝ), (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) →
      MeasurePreserving (fun p : ℝ × ℝ × ℝ => (s1 * (p.1 - 1), s2 * (p.2.1 - 1), s3 * (p.2.2 - 1))) volume volume := by
    intro s1 s2 s3 hs1 hs2 hs3
    have mp1d : ∀ s : ℝ, (s = 1 ∨ s = -1) → MeasurePreserving (fun t : ℝ => s * (t - 1)) volume volume := by
      intro s hs
      have hsub : MeasurePreserving (fun t : ℝ => t - 1) volume volume := measurePreserving_sub_right volume 1
      rcases hs with rfl | rfl
      · simpa using hsub
      · have hneg : MeasurePreserving (fun t : ℝ => -t) volume volume := Measure.measurePreserving_neg volume
        refine (hneg.comp hsub).congr (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
        simp [Function.comp_apply]
    exact (mp1d s1 hs1).prod ((mp1d s2 hs2).prod (mp1d s3 hs3))
  have hvol_S0 : volume S0 = ENNReal.ofReal (4 / 3) := by
    let φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (1 * (p.1 - 1), 1 * (p.2.1 - 1), 1 * (p.2.2 - 1))
    have hmpφ := hmp_corner 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    have hpre : φ ⁻¹' S0 = Sstd := by
      ext ⟨a, b, c⟩; simp only [Set.mem_preimage, φ, S0, Sstd, Set.mem_ofPred_eq, one_mul]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hm0 : MeasurableSet S0 := by
      have : IsOpen S0 := by
        dsimp [S0]
        have : {p : ℝ × ℝ × ℝ | -1 < p.1 ∧ p.1 < 1 ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ -1 < p.2.2 ∧ p.2.2 < 1 ∧ -p.1 - p.2.1 - p.2.2 > 1} =
            {p | -1 < p.1} ∩ ({p | p.1 < 1} ∩ ({p | -1 < p.2.1} ∩ ({p | p.2.1 < 1} ∩ ({p | -1 < p.2.2} ∩ ({p | p.2.2 < 1} ∩ {p | 1 < -p.1 - p.2.1 - p.2.2}))))) := by
          ext p; simp
        rw [this]
        exact (isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_fst continuous_const).inter
            ((isOpen_lt continuous_const (by fun_prop)).inter
              ((isOpen_lt (by fun_prop) continuous_const).inter
                ((isOpen_lt continuous_const (by fun_prop)).inter
                  ((isOpen_lt (by fun_prop) continuous_const).inter
                    (isOpen_lt continuous_const (by fun_prop)))))))
      exact this.measurableSet
    rw [← hmpφ.measure_preimage hm0.nullMeasurableSet, hpre, volume_stdCorner]
  have hvol_S1 : volume S1 = ENNReal.ofReal (4 / 3) := by
    let φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (1 * (p.1 - 1), (-1) * (p.2.1 - 1), (-1) * (p.2.2 - 1))
    have hmpφ := hmp_corner 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
    have hpre : φ ⁻¹' S1 = Sstd := by
      ext ⟨a, b, c⟩; simp only [Set.mem_preimage, φ, S1, Sstd, Set.mem_ofPred_eq, one_mul, neg_one_mul]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hm1 : MeasurableSet S1 := by
      have : IsOpen S1 := by
        dsimp [S1]
        have : {p : ℝ × ℝ × ℝ | -1 < p.1 ∧ p.1 < 1 ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ -1 < p.2.2 ∧ p.2.2 < 1 ∧ -p.1 + p.2.1 + p.2.2 > 1} =
            {p | -1 < p.1} ∩ ({p | p.1 < 1} ∩ ({p | -1 < p.2.1} ∩ ({p | p.2.1 < 1} ∩ ({p | -1 < p.2.2} ∩ ({p | p.2.2 < 1} ∩ {p | 1 < -p.1 + p.2.1 + p.2.2}))))) := by
          ext p; simp
        rw [this]
        exact (isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_fst continuous_const).inter
            ((isOpen_lt continuous_const (by fun_prop)).inter
              ((isOpen_lt (by fun_prop) continuous_const).inter
                ((isOpen_lt continuous_const (by fun_prop)).inter
                  ((isOpen_lt (by fun_prop) continuous_const).inter
                    (isOpen_lt continuous_const (by fun_prop)))))))
      exact this.measurableSet
    rw [← hmpφ.measure_preimage hm1.nullMeasurableSet, hpre, volume_stdCorner]
  have hvol_S2 : volume S2 = ENNReal.ofReal (4 / 3) := by
    let φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => ((-1) * (p.1 - 1), 1 * (p.2.1 - 1), (-1) * (p.2.2 - 1))
    have hmpφ := hmp_corner (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
    have hpre : φ ⁻¹' S2 = Sstd := by
      ext ⟨a, b, c⟩; simp only [Set.mem_preimage, φ, S2, Sstd, Set.mem_ofPred_eq, one_mul, neg_one_mul]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hm2 : MeasurableSet S2 := by
      have : IsOpen S2 := by
        dsimp [S2]
        have : {p : ℝ × ℝ × ℝ | -1 < p.1 ∧ p.1 < 1 ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ -1 < p.2.2 ∧ p.2.2 < 1 ∧ p.1 - p.2.1 + p.2.2 > 1} =
            {p | -1 < p.1} ∩ ({p | p.1 < 1} ∩ ({p | -1 < p.2.1} ∩ ({p | p.2.1 < 1} ∩ ({p | -1 < p.2.2} ∩ ({p | p.2.2 < 1} ∩ {p | 1 < p.1 - p.2.1 + p.2.2}))))) := by
          ext p; simp
        rw [this]
        exact (isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_fst continuous_const).inter
            ((isOpen_lt continuous_const (by fun_prop)).inter
              ((isOpen_lt (by fun_prop) continuous_const).inter
                ((isOpen_lt continuous_const (by fun_prop)).inter
                  ((isOpen_lt (by fun_prop) continuous_const).inter
                    (isOpen_lt continuous_const (by fun_prop)))))))
      exact this.measurableSet
    rw [← hmpφ.measure_preimage hm2.nullMeasurableSet, hpre, volume_stdCorner]
  have hvol_S3 : volume S3 = ENNReal.ofReal (4 / 3) := by
    let φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => ((-1) * (p.1 - 1), (-1) * (p.2.1 - 1), 1 * (p.2.2 - 1))
    have hmpφ := hmp_corner (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
    have hpre : φ ⁻¹' S3 = Sstd := by
      ext ⟨a, b, c⟩; simp only [Set.mem_preimage, φ, S3, Sstd, Set.mem_ofPred_eq, one_mul, neg_one_mul]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hm3 : MeasurableSet S3 := by
      have : IsOpen S3 := by
        dsimp [S3]
        have : {p : ℝ × ℝ × ℝ | -1 < p.1 ∧ p.1 < 1 ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ -1 < p.2.2 ∧ p.2.2 < 1 ∧ p.1 + p.2.1 - p.2.2 > 1} =
            {p | -1 < p.1} ∩ ({p | p.1 < 1} ∩ ({p | -1 < p.2.1} ∩ ({p | p.2.1 < 1} ∩ ({p | -1 < p.2.2} ∩ ({p | p.2.2 < 1} ∩ {p | 1 < p.1 + p.2.1 - p.2.2}))))) := by
          ext p; simp
        rw [this]
        exact (isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_fst continuous_const).inter
            ((isOpen_lt continuous_const (by fun_prop)).inter
              ((isOpen_lt (by fun_prop) continuous_const).inter
                ((isOpen_lt continuous_const (by fun_prop)).inter
                  ((isOpen_lt (by fun_prop) continuous_const).inter
                    (isOpen_lt continuous_const (by fun_prop)))))))
      exact this.measurableSet
    rw [← hmpφ.measure_preimage hm3.nullMeasurableSet, hpre, volume_stdCorner]
  have hvol_C : volume C = ENNReal.ofReal 8 := by
    simp only [C, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hsub_C : (toProd '' T) ∪ (S0 ∪ (S1 ∪ (S2 ∪ S3))) ⊆ C := by
    rintro ⟨a, b, c⟩ h
    rcases h with ⟨x, hx, heq⟩ | h0 | h1 | h2 | h3
    · have ha : |x 0| ≤ 1 := mem_T_coord_abs_le_one hx 0
      have hb : |x 1| ≤ 1 := mem_T_coord_abs_le_one hx 1
      have hc : |x 2| ≤ 1 := mem_T_coord_abs_le_one hx 2
      have h0' : x 0 = a := congr_arg Prod.fst heq
      have h1' : x 1 = b := congr_arg (Prod.fst ∘ Prod.snd) heq
      have h2' : x 2 = c := congr_arg (Prod.snd ∘ Prod.snd) heq
      rw [h0'] at ha; rw [h1'] at hb; rw [h2'] at hc
      exact ⟨abs_le.mp ha, abs_le.mp hb, abs_le.mp hc⟩
    · exact ⟨⟨h0.1.le, h0.2.1.le⟩, ⟨h0.2.2.1.le, h0.2.2.2.1.le⟩, ⟨h0.2.2.2.2.1.le, h0.2.2.2.2.2.1.le⟩⟩
    · exact ⟨⟨h1.1.le, h1.2.1.le⟩, ⟨h1.2.2.1.le, h1.2.2.2.1.le⟩, ⟨h1.2.2.2.2.1.le, h1.2.2.2.2.2.1.le⟩⟩
    · exact ⟨⟨h2.1.le, h2.2.1.le⟩, ⟨h2.2.2.1.le, h2.2.2.2.1.le⟩, ⟨h2.2.2.2.2.1.le, h2.2.2.2.2.2.1.le⟩⟩
    · exact ⟨⟨h3.1.le, h3.2.1.le⟩, ⟨h3.2.2.1.le, h3.2.2.2.1.le⟩, ⟨h3.2.2.2.2.1.le, h3.2.2.2.2.2.1.le⟩⟩
  have hmeas_S : MeasurableSet (S0 ∪ (S1 ∪ (S2 ∪ S3))) := by
    have ho : IsOpen (S0 ∪ (S1 ∪ (S2 ∪ S3))) := by
      have mkO : ∀ (f : ℝ × ℝ × ℝ → ℝ), Continuous f →
          IsOpen {p : ℝ × ℝ × ℝ | -1 < p.1 ∧ p.1 < 1 ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ -1 < p.2.2 ∧ p.2.2 < 1 ∧ f p > 1} := by
        intro f hf
        have : {p : ℝ × ℝ × ℝ | -1 < p.1 ∧ p.1 < 1 ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ -1 < p.2.2 ∧ p.2.2 < 1 ∧ f p > 1} =
            {p | -1 < p.1} ∩ ({p | p.1 < 1} ∩ ({p | -1 < p.2.1} ∩ ({p | p.2.1 < 1} ∩ ({p | -1 < p.2.2} ∩ ({p | p.2.2 < 1} ∩ {p | 1 < f p}))))) := by
          ext p; simp
        rw [this]
        exact (isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_fst continuous_const).inter
            ((isOpen_lt continuous_const (by fun_prop)).inter
              ((isOpen_lt (by fun_prop) continuous_const).inter
                ((isOpen_lt continuous_const (by fun_prop)).inter
                  ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const hf))))))
      exact (mkO _ (by fun_prop)).union ((mkO _ (by fun_prop)).union ((mkO _ (by fun_prop)).union (mkO _ (by fun_prop))))
    exact ho.measurableSet
  have hdisj_T_S : Disjoint (toProd '' T) (S0 ∪ (S1 ∪ (S2 ∪ S3))) := by
    rw [Set.disjoint_left]
    rintro ⟨a, b, c⟩ ⟨x, hx, heq⟩ hS
    have h0' : x 0 = a := congr_arg Prod.fst heq
    have h1' : x 1 = b := congr_arg (Prod.fst ∘ Prod.snd) heq
    have h2' : x 2 = c := congr_arg (Prod.snd ∘ Prod.snd) heq
    rcases mem_T_facet_bounds hx with ⟨f0, f1, f2, f3⟩
    rw [h0', h1', h2'] at f0 f1 f2 f3
    rcases hS with h | h | h | h <;> linarith [h.2.2.2.2.2.2]
  have hdisj_01 : Disjoint S0 S1 := Set.disjoint_left.mpr fun p hp0 hp1 => by linarith [hp0.1, hp0.2.2.2.2.2.2, hp1.2.2.2.2.2.2]
  have hdisj_02 : Disjoint S0 S2 := Set.disjoint_left.mpr fun p hp0 hp2 => by linarith [hp0.2.2.1, hp0.2.2.2.2.2.2, hp2.2.2.2.2.2.2]
  have hdisj_03 : Disjoint S0 S3 := Set.disjoint_left.mpr fun p hp0 hp3 => by linarith [hp0.2.2.2.2.1, hp0.2.2.2.2.2.2, hp3.2.2.2.2.2.2]
  have hdisj_12 : Disjoint S1 S2 := Set.disjoint_left.mpr fun p hp1 hp2 => by linarith [hp1.2.2.2.2.2.1, hp1.2.2.2.2.2.2, hp2.2.2.2.2.2.2]
  have hdisj_13 : Disjoint S1 S3 := Set.disjoint_left.mpr fun p hp1 hp3 => by linarith [hp1.2.2.2.1, hp1.2.2.2.2.2.2, hp3.2.2.2.2.2.2]
  have hdisj_23 : Disjoint S2 S3 := Set.disjoint_left.mpr fun p hp2 hp3 => by linarith [hp2.2.1, hp2.2.2.2.2.2.2, hp3.2.2.2.2.2.2]
  have hm_each : MeasurableSet S0 ∧ MeasurableSet S1 ∧ MeasurableSet S2 ∧ MeasurableSet S3 := by
    have mkM : ∀ (f : ℝ × ℝ × ℝ → ℝ), Continuous f →
        MeasurableSet {p : ℝ × ℝ × ℝ | -1 < p.1 ∧ p.1 < 1 ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ -1 < p.2.2 ∧ p.2.2 < 1 ∧ f p > 1} := by
      intro f hf
      have : {p : ℝ × ℝ × ℝ | -1 < p.1 ∧ p.1 < 1 ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ -1 < p.2.2 ∧ p.2.2 < 1 ∧ f p > 1} =
          {p | -1 < p.1} ∩ ({p | p.1 < 1} ∩ ({p | -1 < p.2.1} ∩ ({p | p.2.1 < 1} ∩ ({p | -1 < p.2.2} ∩ ({p | p.2.2 < 1} ∩ {p | 1 < f p}))))) := by
        ext p; simp
      rw [this]
      exact ((isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt continuous_const (by fun_prop)).inter
            ((isOpen_lt (by fun_prop) continuous_const).inter
              ((isOpen_lt continuous_const (by fun_prop)).inter
                ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const hf))))))).measurableSet
    exact ⟨mkM _ (by fun_prop), mkM _ (by fun_prop), mkM _ (by fun_prop), mkM _ (by fun_prop)⟩
  have hvol_unionS : volume (S0 ∪ (S1 ∪ (S2 ∪ S3))) = ENNReal.ofReal (16 / 3) := by
    rw [measure_union (Disjoint.union_right hdisj_01 (Disjoint.union_right hdisj_02 hdisj_03))
          (hm_each.2.1.union (hm_each.2.2.1.union hm_each.2.2.2)),
        measure_union (Disjoint.union_right hdisj_12 hdisj_13) (hm_each.2.2.1.union hm_each.2.2.2),
        measure_union hdisj_23 hm_each.2.2.2,
        hvol_S0, hvol_S1, hvol_S2, hvol_S3]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hvol_T_eq : volume T = volume (toProd '' T) := by
    have hpre : toProd ⁻¹' (toProd '' T) = T := Set.preimage_image_eq T hbij.1
    have hmeas_img : MeasurableSet (toProd '' T) := by
      have hT_eq : T = HPoly := Set.Subset.antisymm T_subset_HPoly HPoly_subset_T
      have hT_closed : IsClosed T := by
        rw [hT_eq]
        have : HPoly = {x : E | -x 0 - x 1 - x 2 ≤ 1} ∩ ({x | -x 0 + x 1 + x 2 ≤ 1} ∩ ({x | x 0 - x 1 + x 2 ≤ 1} ∩ {x | x 0 + x 1 - x 2 ≤ 1})) := by
          ext x; simp [HPoly]
        rw [this]
        have p0 : Continuous (fun x : E => x 0) := PiLp.continuous_apply 2 _ 0
        have p1 : Continuous (fun x : E => x 1) := PiLp.continuous_apply 2 _ 1
        have p2 : Continuous (fun x : E => x 2) := PiLp.continuous_apply 2 _ 2
        exact (isClosed_le (by fun_prop) continuous_const).inter
          ((isClosed_le (by fun_prop) continuous_const).inter
            ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)))
      let hHomeo : Homeomorph E (ℝ × ℝ × ℝ) :=
        { toFun := toProd
          invFun := fun p => !₂[p.1, p.2.1, p.2.2]
          left_inv := fun x => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨a, b, c⟩ => rfl
          continuous_toFun := by
            have p0 : Continuous (fun x : E => x 0) := PiLp.continuous_apply 2 _ 0
            have p1 : Continuous (fun x : E => x 1) := PiLp.continuous_apply 2 _ 1
            have p2 : Continuous (fun x : E => x 2) := PiLp.continuous_apply 2 _ 2
            exact p0.prodMk (p1.prodMk p2)
          continuous_invFun := by
            refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
            refine continuous_pi fun i => ?_
            fin_cases i
            · exact continuous_fst
            · exact continuous_fst.comp continuous_snd
            · exact continuous_snd.comp continuous_snd }
      change MeasurableSet (hHomeo '' T); exact (hHomeo.isClosed_image.mpr hT_closed).measurableSet
    rw [← hmp.measure_preimage hmeas_img.nullMeasurableSet, hpre]
  have hsum_le : volume (toProd '' T) + volume (S0 ∪ (S1 ∪ (S2 ∪ S3))) ≤ volume C := by
    rw [← measure_union hdisj_T_S hmeas_S]
    exact measure_mono hsub_C
  rw [← hvol_T_eq, hvol_unionS, hvol_C] at hsum_le
  have h8 : ENNReal.ofReal 8 = ENNReal.ofReal (8 / 3) + ENNReal.ofReal (16 / 3) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; congr 1; norm_num
  rw [h8] at hsum_le
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum_le

end Tet
