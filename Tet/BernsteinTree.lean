module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Tet.BernsteinNat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tet.BernsteinTree

2D+1D triangular-radial Bernstein subdivision engine over pure biased GMP-`Nat`,
with dyadic linear-form pruning for Chart 2 (`3*u + 6*p0 + 3*p1 + 2*p2 ≥ 3`).

Grid layout for degree `D`:
`grid : List (List (List Nat))`
- outer index `c ∈ [0, D]` (exponent of `p2`)
- middle index `t ∈ [0, D - c]` (exponent of `p1`; exponent of `p0` is `D - c - t`)
- inner index `j ∈ [0, D]` (radial exponent of `u`; exponent of `v` is `D - j`)

Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Tet

/-- Well-formedness of a degree-`D` 2D+1D triangular-radial Bernstein grid. -/
def GridWF (D : Nat) (grid : List (List (List Nat))) : Prop :=
  grid.length = D + 1 ∧
  ∀ c : Fin (D + 1),
    (grid.getD c.val []).length = D - c.val + 1 ∧
    ∀ t : Fin (D - c.val + 1),
      ((grid.getD c.val []).getD t.val []).length = D + 1

/-- Real 2D+1D Bernstein evaluation of a biased `Nat` grid. -/
noncomputable def evalB21 (D bias : Nat) (grid : List (List (List Nat)))
    (p0 p1 p2 u v : ℝ) : ℝ :=
  ∑ c : Fin (D + 1),
    ((Nat.choose D c.val : Nat) : ℝ) * p2 ^ c.val *
      ∑ t : Fin (D - c.val + 1),
        ((Nat.choose (D - c.val) t.val : Nat) : ℝ) *
          p0 ^ (D - c.val - t.val) * p1 ^ t.val *
          evalB1R D (unbiasRow bias ((grid.getD c.val []).getD t.val [])) u v

/-- Split a list of rows radially in one pass (computes `dc1DSplitNat` once per row). -/
def radSplitSliceNat : List (List Nat) → List (List Nat) × List (List Nat)
  | [] => ([], [])
  | row :: rest =>
    match dc1DSplitNat row, radSplitSliceNat rest with
    | (l, r), (ls, rs) => (l :: ls, r :: rs)

/-- Split an entire 2D+1D grid radially in one pass. -/
def radSplitGridNat : List (List (List Nat)) → List (List (List Nat)) × List (List (List Nat))
  | [] => ([], [])
  | sl :: rest =>
    match radSplitSliceNat sl, radSplitGridNat rest with
    | (l, r), (ls, rs) => (l :: ls, r :: rs)

/-- Extract column `j` from a list of rows. -/
def getColNat (j : Nat) : List (List Nat) → List Nat
  | [] => []
  | r :: rs => r.getD j 0 :: getColNat j rs

/-- Transpose a `m × n` rectangular matrix of `Nat`s (given target width `n`). -/
def transposeNat (n : Nat) (rows : List (List Nat)) : List (List Nat) :=
  (List.range n).map fun j => getColNat j rows

/-- Split one `c`-slice along edge `e0` (`p0` vs `p1`). -/
def angSplitSliceNat (D : Nat) (sl : List (List Nat)) : List (List Nat) × List (List Nat) :=
  match radSplitSliceNat (transposeNat (Nat.add D 1) sl) with
  | (l, r) => (transposeNat sl.length l, transposeNat sl.length r)

/-- Split an entire 2D+1D grid along edge `e0` (`p0` vs `p1`). -/
def angSplitGridNat (D : Nat) : List (List (List Nat)) → List (List (List Nat)) × List (List (List Nat))
  | [] => ([], [])
  | sl :: rest =>
    match angSplitSliceNat D sl, angSplitGridNat D rest with
    | (l, r), (ls, rs) => (l :: ls, r :: rs)

/-- Cyclic triangle rotation: `(p0, p1, p2) ↦ (p1, p2, p0)` and `(V0, V1, V2) ↦ (V1, V2, V0)`. -/
def rotSliceNat (D c' : Nat) (grid : List (List (List Nat))) : List (List Nat) :=
  (List.range (Nat.add (Nat.sub D c') 1)).map fun t' =>
    (grid.getD t' []).getD (Nat.sub (Nat.sub D c') t') []

def rotGridNat (D : Nat) (grid : List (List (List Nat))) : List (List (List Nat)) :=
  (List.range (Nat.add D 1)).map fun c' => rotSliceNat D c' grid

/-- Check every entry in a row is strictly `< bias`. -/
def allLtNat (bias : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => if Nat.blt x bias then allLtNat bias xs else false

def allSliceLtNat (bias : Nat) : List (List Nat) → Bool
  | [] => true
  | r :: rs => if allLtNat bias r then allSliceLtNat bias rs else false

def allGridLtNat (bias : Nat) : List (List (List Nat)) → Bool
  | [] => true
  | sl :: sls => if allSliceLtNat bias sl then allGridLtNat bias sls else false

/-- Subdivision certificate tree for 2D+1D Bernstein negativity. -/
inductive BernTree where
  | leafNeg
  | leafPruned
  | rot (t : BernTree)
  | splitRad (l r : BernTree)
  | splitE0 (l r : BernTree)

/-- Dyadic linear-form pruning test:
    `3 * uLo / denU + min(w0, w1, w2) / denP ≥ 3`
    i.e. `3 * denU * denP ≤ 3 * uLo * denP + min(w0, w1, w2) * denU`. -/
def pruneOk (w0 w1 w2 denP uLo denU : Nat) : Bool :=
  let wMin := Nat.min w0 (Nat.min w1 w2)
  Nat.ble (Nat.mul 3 (Nat.mul denU denP))
          (Nat.add (Nat.mul 3 (Nat.mul uLo denP)) (Nat.mul wMin denU))

/-- Pure GMP-`Nat` recursive verifier for a `BernTree`. -/
def checkBernTree (D bias : Nat) (allowPrune : Bool)
    (w0 w1 w2 denP uLo denU : Nat) : BernTree → List (List (List Nat)) → Bool
  | .leafNeg, grid => allGridLtNat bias grid
  | .leafPruned, _ => if allowPrune then pruneOk w0 w1 w2 denP uLo denU else false
  | .rot t, grid =>
    checkBernTree D bias allowPrune w1 w2 w0 denP uLo denU t (rotGridNat D grid)
  | .splitRad l r, grid =>
    match radSplitGridNat grid with
    | (gL, gR) =>
      let u2 := Nat.mul 2 uLo
      let d2 := Nat.mul 2 denU
      if checkBernTree D bias allowPrune w0 w1 w2 denP u2 d2 l gL then
        checkBernTree D bias allowPrune w0 w1 w2 denP (Nat.add u2 1) d2 r gR
      else false
  | .splitE0 l r, grid =>
    match angSplitGridNat D grid with
    | (gL, gR) =>
      let w01 := Nat.add w0 w1
      let d2 := Nat.mul 2 denP
      if checkBernTree D bias allowPrune (Nat.mul 2 w0) w01 (Nat.mul 2 w2) d2 uLo denU l gL then
        checkBernTree D bias allowPrune w01 (Nat.mul 2 w1) (Nat.mul 2 w2) d2 uLo denU r gR
      else false

/-! ### Helper Lemmas: `allGridLtNat` -/

lemma allLtNat_sound (bias : Nat) : ∀ (row : List Nat), allLtNat bias row = true →
    ∀ j, j < row.length → row.getD j 0 < bias
  | [], _, _, h => by simp at h
  | x :: xs, hok, 0, _ => by
    simp only [allLtNat] at hok
    cases hlt : Nat.blt x bias
    · rw [hlt] at hok; simp at hok
    · simp only [List.getD_cons_zero]
      exact Nat.blt_eq.mp hlt
  | x :: xs, hok, j + 1, hj => by
    simp only [allLtNat] at hok
    cases hlt : Nat.blt x bias
    · rw [hlt] at hok; simp at hok
    · rw [hlt] at hok; simp only [↓reduceIte] at hok
      simp only [List.getD_cons_succ]
      exact allLtNat_sound bias xs hok j (by simp at hj; omega)

lemma allSliceLtNat_sound (bias : Nat) : ∀ (sl : List (List Nat)), allSliceLtNat bias sl = true →
    ∀ t, t < sl.length → allLtNat bias (sl.getD t []) = true
  | [], _, _, h => by simp at h
  | r :: rs, hok, 0, _ => by
    simp only [allSliceLtNat] at hok
    cases hr : allLtNat bias r
    · rw [hr] at hok; simp at hok
    · simp only [List.getD_cons_zero]; exact hr
  | r :: rs, hok, t + 1, ht => by
    simp only [allSliceLtNat] at hok
    cases hr : allLtNat bias r
    · rw [hr] at hok; simp at hok
    · rw [hr] at hok; simp only [↓reduceIte] at hok
      simp only [List.getD_cons_succ]
      exact allSliceLtNat_sound bias rs hok t (by simp at ht; omega)

lemma allGridLtNat_sound (bias : Nat) : ∀ (grid : List (List (List Nat))), allGridLtNat bias grid = true →
    ∀ c, c < grid.length → allSliceLtNat bias (grid.getD c []) = true
  | [], _, _, h => by simp at h
  | sl :: sls, hok, 0, _ => by
    simp only [allGridLtNat] at hok
    cases hsl : allSliceLtNat bias sl
    · rw [hsl] at hok; simp at hok
    · simp only [List.getD_cons_zero]; exact hsl
  | sl :: sls, hok, c + 1, hc => by
    simp only [allGridLtNat] at hok
    cases hsl : allSliceLtNat bias sl
    · rw [hsl] at hok; simp at hok
    · rw [hsl] at hok; simp only [↓reduceIte] at hok
      simp only [List.getD_cons_succ]
      exact allGridLtNat_sound bias sls hok c (by simp at hc; omega)

/-- Partition of unity for 1D Bernstein basis: `∑ j, C(d,j) u^j v^(d-j) = (u + v)^d`. -/
lemma bern1_partition (d : Nat) (u v : ℝ) :
    ∑ j : Fin (d + 1), ((Nat.choose d j.val : Nat) : ℝ) * u ^ j.val * v ^ (d - j.val) =
      (u + v) ^ d := by
  rw [add_pow, Fin.sum_univ_eq_sum_range (fun k => ((Nat.choose d k : Nat) : ℝ) * u ^ k * v ^ (d - k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma evalB1R_neg_of_all_lt (bias d : Nat) (row : List Nat) (hlen : row.length = d + 1)
    (hok : allLtNat bias row = true) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    evalB1R d (unbiasRow bias row) u v < 0 := by
  have hle : evalB1R d (unbiasRow bias row) u v ≤
      ∑ j : Fin (d + 1), (-1 : ℝ) * (((Nat.choose d j.val : Nat) : ℝ) * u ^ j.val * v ^ (d - j.val)) := by
    unfold evalB1R
    refine Finset.sum_le_sum fun j _ => ?_
    rw [unbiasRow_getD bias row j.val (by rw [hlen]; exact j.isLt)]
    have hlt : row.getD j.val 0 < bias := allLtNat_sound bias row hok j.val (by rw [hlen]; exact j.isLt)
    have hdiff : ((row.getD j.val 0 : Nat) : ℝ) - (bias : ℝ) ≤ -1 := by
      have : ((row.getD j.val 0 : Nat) : ℝ) + 1 ≤ (bias : ℝ) := by exact_mod_cast hlt
      linarith
    have hcoef : 0 ≤ ((Nat.choose d j.val : Nat) : ℝ) * u ^ j.val * v ^ (d - j.val) := by positivity
    nlinarith
  rw [← Finset.mul_sum, bern1_partition, huv, one_pow] at hle
  linarith

lemma evalB21_neg_of_allGridLtNat (D bias : Nat) (grid : List (List (List Nat)))
    (hwf : GridWF D grid) (hok : allGridLtNat bias grid = true)
    {p0 p1 p2 u v : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp : p0 + p1 + p2 = 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    evalB21 D bias grid p0 p1 p2 u v < 0 := by
  have h1 : ∀ c : Fin (D + 1),
      ∑ t : Fin (D - c.val + 1),
        ((Nat.choose (D - c.val) t.val : Nat) : ℝ) * p0 ^ (D - c.val - t.val) * p1 ^ t.val *
          evalB1R D (unbiasRow bias ((grid.getD c.val []).getD t.val [])) u v ≤
      -(p0 + p1) ^ (D - c.val) := by
    intro c
    have hsl := allGridLtNat_sound bias grid hok c.val (by rw [hwf.1]; exact c.isLt)
    have hle : ∑ t : Fin (D - c.val + 1),
        ((Nat.choose (D - c.val) t.val : Nat) : ℝ) * p0 ^ (D - c.val - t.val) * p1 ^ t.val *
          evalB1R D (unbiasRow bias ((grid.getD c.val []).getD t.val [])) u v ≤
        ∑ t : Fin (D - c.val + 1),
          (-1 : ℝ) * (((Nat.choose (D - c.val) t.val : Nat) : ℝ) * p1 ^ t.val * p0 ^ (D - c.val - t.val)) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have hrow := allSliceLtNat_sound bias _ hsl t.val (by rw [(hwf.2 c).1]; exact t.isLt)
      have hrow_le : evalB1R D (unbiasRow bias ((grid.getD c.val []).getD t.val [])) u v ≤ -1 := by
        -- Actually we already proved ≤ -1 inside evalB1R_neg_of_all_lt, let's just prove < 0 directly below!
        -- Wait: we only need < 0! Let's use strictness via a positive term or ≤ -1!
        have hle1 : evalB1R D (unbiasRow bias ((grid.getD c.val []).getD t.val [])) u v ≤
            ∑ j : Fin (D + 1), (-1 : ℝ) * (((Nat.choose D j.val : Nat) : ℝ) * u ^ j.val * v ^ (D - j.val)) := by
          unfold evalB1R
          refine Finset.sum_le_sum fun j _ => ?_
          rw [unbiasRow_getD bias _ j.val (by rw [(hwf.2 c).2 t]; exact j.isLt)]
          have hlt : ((grid.getD c.val []).getD t.val []).getD j.val 0 < bias :=
            allLtNat_sound bias _ hrow j.val (by rw [(hwf.2 c).2 t]; exact j.isLt)
          have hdiff : ((((grid.getD c.val []).getD t.val []).getD j.val 0 : Nat) : ℝ) - (bias : ℝ) ≤ -1 := by
            have : ((((grid.getD c.val []).getD t.val []).getD j.val 0 : Nat) : ℝ) + 1 ≤ (bias : ℝ) := by
              exact_mod_cast hlt
            linarith
          have hcoef : 0 ≤ ((Nat.choose D j.val : Nat) : ℝ) * u ^ j.val * v ^ (D - j.val) := by positivity
          nlinarith
        rw [← Finset.mul_sum, bern1_partition, huv, one_pow] at hle1
        linarith
      have hcoef : 0 ≤ ((Nat.choose (D - c.val) t.val : Nat) : ℝ) * p0 ^ (D - c.val - t.val) * p1 ^ t.val := by
        positivity
      nlinarith
    rw [← Finset.mul_sum, bern1_partition, add_comm p1 p0] at hle
    linarith
  have houter : evalB21 D bias grid p0 p1 p2 u v ≤
      ∑ c : Fin (D + 1), (-1 : ℝ) * (((Nat.choose D c.val : Nat) : ℝ) * p2 ^ c.val * (p0 + p1) ^ (D - c.val)) := by
    unfold evalB21
    refine Finset.sum_le_sum fun c _ => ?_
    have hc := h1 c
    have hcoef : 0 ≤ ((Nat.choose D c.val : Nat) : ℝ) * p2 ^ c.val := by positivity
    nlinarith
  rw [← Finset.mul_sum, bern1_partition] at houter
  have hsum : p2 + (p0 + p1) = 1 := by linarith
  rw [hsum, one_pow] at houter
  linarith

/-! ### Helper Lemmas: `radSplitGridNat` -/

lemma radSplitSliceNat_spec : ∀ (sl : List (List Nat)),
    (radSplitSliceNat sl).1.length = sl.length ∧
    (radSplitSliceNat sl).2.length = sl.length ∧
    (∀ t, t < sl.length → (radSplitSliceNat sl).1.getD t [] = (dc1DSplitNat (sl.getD t [])).1) ∧
    (∀ t, t < sl.length → (radSplitSliceNat sl).2.getD t [] = (dc1DSplitNat (sl.getD t [])).2)
  | [] => ⟨rfl, rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | row :: rest => by
    have ih := radSplitSliceNat_spec rest
    refine ⟨by simp [radSplitSliceNat, ih.1], by simp [radSplitSliceNat, ih.2.1], ?_, ?_⟩
    · intro t ht
      cases t with
      | zero => simp [radSplitSliceNat]
      | succ t' =>
        simp only [radSplitSliceNat, List.getD_cons_succ]
        exact ih.2.2.1 t' (by simp at ht; omega)
    · intro t ht
      cases t with
      | zero => simp [radSplitSliceNat]
      | succ t' =>
        simp only [radSplitSliceNat, List.getD_cons_succ]
        exact ih.2.2.2 t' (by simp at ht; omega)

lemma radSplitGridNat_spec : ∀ (grid : List (List (List Nat))),
    (radSplitGridNat grid).1.length = grid.length ∧
    (radSplitGridNat grid).2.length = grid.length ∧
    (∀ c, c < grid.length → (radSplitGridNat grid).1.getD c [] = (radSplitSliceNat (grid.getD c [])).1) ∧
    (∀ c, c < grid.length → (radSplitGridNat grid).2.getD c [] = (radSplitSliceNat (grid.getD c [])).2)
  | [] => ⟨rfl, rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | sl :: rest => by
    have ih := radSplitGridNat_spec rest
    refine ⟨by simp [radSplitGridNat, ih.1], by simp [radSplitGridNat, ih.2.1], ?_, ?_⟩
    · intro c hc
      cases c with
      | zero => simp [radSplitGridNat]
      | succ c' =>
        simp only [radSplitGridNat, List.getD_cons_succ]
        exact ih.2.2.1 c' (by simp at hc; omega)
    · intro c hc
      cases c with
      | zero => simp [radSplitGridNat]
      | succ c' =>
        simp only [radSplitGridNat, List.getD_cons_succ]
        exact ih.2.2.2 c' (by simp at hc; omega)

theorem radSplitGridNat_sound (D bias : Nat) (grid : List (List (List Nat))) (hwf : GridWF D grid)
    {p0 p1 p2 u v : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    GridWF D (radSplitGridNat grid).1 ∧
    GridWF D (radSplitGridNat grid).2 ∧
    (u ≤ v → evalB21 D bias grid p0 p1 p2 u v ≤ evalB21 D bias (radSplitGridNat grid).1 p0 p1 p2 (2 * u) (v - u)) ∧
    (v ≤ u → evalB21 D bias grid p0 p1 p2 u v ≤ evalB21 D bias (radSplitGridNat grid).2 p0 p1 p2 (u - v) (2 * v)) := by
  have hg := radSplitGridNat_spec grid
  have hwf1 : GridWF D (radSplitGridNat grid).1 := by
    refine ⟨by rw [hg.1, hwf.1], fun c => ?_⟩
    have hc : c.val < grid.length := by rw [hwf.1]; exact c.isLt
    rw [hg.2.2.1 c.val hc]
    have hs := radSplitSliceNat_spec (grid.getD c.val [])
    refine ⟨by rw [hs.1, (hwf.2 c).1], fun t => ?_⟩
    have ht : t.val < (grid.getD c.val []).length := by rw [(hwf.2 c).1]; exact t.isLt
    rw [hs.2.2.1 t.val ht]
    exact (dc1DSplitNat_sound bias D _ ((hwf.2 c).2 t) hu hv).1
  have hwf2 : GridWF D (radSplitGridNat grid).2 := by
    refine ⟨by rw [hg.2.1, hwf.1], fun c => ?_⟩
    have hc : c.val < grid.length := by rw [hwf.1]; exact c.isLt
    rw [hg.2.2.2 c.val hc]
    have hs := radSplitSliceNat_spec (grid.getD c.val [])
    refine ⟨by rw [hs.2.1, (hwf.2 c).1], fun t => ?_⟩
    have ht : t.val < (grid.getD c.val []).length := by rw [(hwf.2 c).1]; exact t.isLt
    rw [hs.2.2.2 t.val ht]
    exact (dc1DSplitNat_sound bias D _ ((hwf.2 c).2 t) hu hv).2.1
  refine ⟨hwf1, hwf2, ?_, ?_⟩
  · intro huv
    unfold evalB21
    refine Finset.sum_le_sum fun c _ => ?_
    have hcoefc : 0 ≤ ((Nat.choose D c.val : Nat) : ℝ) * p2 ^ c.val := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hcoefc
    refine Finset.sum_le_sum fun t _ => ?_
    have hcoeft : 0 ≤ ((Nat.choose (D - c.val) t.val : Nat) : ℝ) * p0 ^ (D - c.val - t.val) * p1 ^ t.val := by
      positivity
    refine mul_le_mul_of_nonneg_left ?_ hcoeft
    have hc : c.val < grid.length := by rw [hwf.1]; exact c.isLt
    have ht : t.val < (grid.getD c.val []).length := by rw [(hwf.2 c).1]; exact t.isLt
    rw [hg.2.2.1 c.val hc, (radSplitSliceNat_spec _).2.2.1 t.val ht]
    exact (dc1DSplitNat_sound bias D _ ((hwf.2 c).2 t) hu hv).2.2.1 huv
  · intro hvu
    unfold evalB21
    refine Finset.sum_le_sum fun c _ => ?_
    have hcoefc : 0 ≤ ((Nat.choose D c.val : Nat) : ℝ) * p2 ^ c.val := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hcoefc
    refine Finset.sum_le_sum fun t _ => ?_
    have hcoeft : 0 ≤ ((Nat.choose (D - c.val) t.val : Nat) : ℝ) * p0 ^ (D - c.val - t.val) * p1 ^ t.val := by
      positivity
    refine mul_le_mul_of_nonneg_left ?_ hcoeft
    have hc : c.val < grid.length := by rw [hwf.1]; exact c.isLt
    have ht : t.val < (grid.getD c.val []).length := by rw [(hwf.2 c).1]; exact t.isLt
    rw [hg.2.2.2 c.val hc, (radSplitSliceNat_spec _).2.2.2 t.val ht]
    exact (dc1DSplitNat_sound bias D _ ((hwf.2 c).2 t) hu hv).2.2.2 hvu

/-! ### Helper Lemmas: `transposeNat` and `angSplitGridNat` -/

lemma getColNat_length (j : Nat) : ∀ rows : List (List Nat), (getColNat j rows).length = rows.length
  | [] => rfl
  | _ :: rs => by simp [getColNat, getColNat_length j rs]

lemma getColNat_getD (j : Nat) : ∀ (rows : List (List Nat)) (i : Nat), i < rows.length →
    (getColNat j rows).getD i 0 = (rows.getD i []).getD j 0
  | [], _, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: rs, i + 1, hi => by
    simp only [getColNat, List.getD_cons_succ]
    exact getColNat_getD j rs i (by simp at hi; omega)

lemma transposeNat_length (n : Nat) (rows : List (List Nat)) :
    (transposeNat n rows).length = n := by
  simp [transposeNat]

lemma transposeNat_getD (n : Nat) (rows : List (List Nat)) (j : Nat) (hj : j < n) :
    (transposeNat n rows).getD j [] = getColNat j rows := by
  rw [transposeNat, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj, Option.map_some, Option.getD_some]

lemma angSplitSliceNat_spec (D d : Nat) (sl : List (List Nat))
    (hlen : sl.length = d + 1) (hrows : ∀ t : Fin (d + 1), (sl.getD t.val []).length = D + 1) :
    (angSplitSliceNat D sl).1.length = d + 1 ∧
    (angSplitSliceNat D sl).2.length = d + 1 ∧
    (∀ t : Fin (d + 1), ((angSplitSliceNat D sl).1.getD t.val []).length = D + 1) ∧
    (∀ t : Fin (d + 1), ((angSplitSliceNat D sl).2.getD t.val []).length = D + 1) ∧
    (∀ (t : Fin (d + 1)) (j : Fin (D + 1)),
      ((angSplitSliceNat D sl).1.getD t.val []).getD j.val 0 =
        (dc1DSplitNat (getColNat j.val sl)).1.getD t.val 0) ∧
    (∀ (t : Fin (d + 1)) (j : Fin (D + 1)),
      ((angSplitSliceNat D sl).2.getD t.val []).getD j.val 0 =
        (dc1DSplitNat (getColNat j.val sl)).2.getD t.val 0) := by
  have _ := hrows
  set cols := transposeNat (Nat.add D 1) sl
  have hclen : cols.length = D + 1 := by simp [cols, transposeNat_length, Nat.add_eq]
  have hrad := radSplitSliceNat_spec cols
  refine ⟨by simp [angSplitSliceNat, transposeNat_length, hlen],
          by simp [angSplitSliceNat, transposeNat_length, hlen], ?_, ?_, ?_, ?_⟩
  · intro t
    simp only [angSplitSliceNat]
    rw [transposeNat_getD _ _ t.val (by rw [hlen]; exact t.isLt), getColNat_length, hrad.1, hclen]
  · intro t
    simp only [angSplitSliceNat]
    rw [transposeNat_getD _ _ t.val (by rw [hlen]; exact t.isLt), getColNat_length, hrad.2.1, hclen]
  · intro t j
    simp only [angSplitSliceNat]
    rw [transposeNat_getD _ _ t.val (by rw [hlen]; exact t.isLt),
        getColNat_getD t.val _ j.val (by rw [hrad.1, hclen]; exact j.isLt),
        hrad.2.2.1 j.val (by rw [hclen]; exact j.isLt)]
    simp only [cols]
    rw [transposeNat_getD _ _ j.val (by simp [Nat.add_eq]; omega)]
  · intro t j
    simp only [angSplitSliceNat]
    rw [transposeNat_getD _ _ t.val (by rw [hlen]; exact t.isLt),
        getColNat_getD t.val _ j.val (by rw [hrad.2.1, hclen]; exact j.isLt),
        hrad.2.2.2 j.val (by rw [hclen]; exact j.isLt)]
    simp only [cols]
    rw [transposeNat_getD _ _ j.val (by simp [Nat.add_eq]; omega)]

lemma angSplitGridNat_spec (D : Nat) : ∀ (grid : List (List (List Nat))),
    (angSplitGridNat D grid).1.length = grid.length ∧
    (angSplitGridNat D grid).2.length = grid.length ∧
    (∀ c, c < grid.length → (angSplitGridNat D grid).1.getD c [] = (angSplitSliceNat D (grid.getD c [])).1) ∧
    (∀ c, c < grid.length → (angSplitGridNat D grid).2.getD c [] = (angSplitSliceNat D (grid.getD c [])).2)
  | [] => ⟨rfl, rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | sl :: rest => by
    have ih := angSplitGridNat_spec D rest
    refine ⟨by simp [angSplitGridNat, ih.1], by simp [angSplitGridNat, ih.2.1], ?_, ?_⟩
    · intro c hc
      cases c with
      | zero => simp [angSplitGridNat]
      | succ c' =>
        simp only [angSplitGridNat, List.getD_cons_succ]
        exact ih.2.2.1 c' (by simp at hc; omega)
    · intro c hc
      cases c with
      | zero => simp [angSplitGridNat]
      | succ c' =>
        simp only [angSplitGridNat, List.getD_cons_succ]
        exact ih.2.2.2 c' (by simp at hc; omega)

/-- Swap the `t` and `j` sums inside one `c`-slice of `evalB21`. -/
lemma slice_swap_sum (D d bias : Nat) (sl : List (List Nat))
    (hlen : sl.length = d + 1) (hrows : ∀ t : Fin (d + 1), (sl.getD t.val []).length = D + 1)
    (p0 p1 u v : ℝ) :
    (∑ t : Fin (d + 1),
      ((Nat.choose d t.val : Nat) : ℝ) * p0 ^ (d - t.val) * p1 ^ t.val *
        evalB1R D (unbiasRow bias (sl.getD t.val [])) u v) =
    (∑ j : Fin (D + 1),
      ((Nat.choose D j.val : Nat) : ℝ) * u ^ j.val * v ^ (D - j.val) *
        evalB1R d (unbiasRow bias (getColNat j.val sl)) p1 p0) := by
  simp only [evalB1R, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  rw [unbiasRow_getD bias (sl.getD t.val []) j.val (by rw [hrows t]; exact j.isLt),
      unbiasRow_getD bias (getColNat j.val sl) t.val (by rw [getColNat_length, hlen]; exact t.isLt),
      getColNat_getD j.val sl t.val (by rw [hlen]; exact t.isLt)]
  ring

theorem angSplitGridNat_sound (D bias : Nat) (grid : List (List (List Nat))) (hwf : GridWF D grid)
    {p0 p1 p2 u v : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    GridWF D (angSplitGridNat D grid).1 ∧
    GridWF D (angSplitGridNat D grid).2 ∧
    (p1 ≤ p0 → evalB21 D bias grid p0 p1 p2 u v ≤
      evalB21 D bias (angSplitGridNat D grid).1 (p0 - p1) (2 * p1) p2 u v) ∧
    (p0 ≤ p1 → evalB21 D bias grid p0 p1 p2 u v ≤
      evalB21 D bias (angSplitGridNat D grid).2 (2 * p0) (p1 - p0) p2 u v) := by
  have hg := angSplitGridNat_spec D grid
  have hwf1 : GridWF D (angSplitGridNat D grid).1 := by
    refine ⟨by rw [hg.1, hwf.1], fun c => ?_⟩
    have hc : c.val < grid.length := by rw [hwf.1]; exact c.isLt
    rw [hg.2.2.1 c.val hc]
    have hs := angSplitSliceNat_spec D (D - c.val) (grid.getD c.val []) (hwf.2 c).1 (hwf.2 c).2
    exact ⟨hs.1, hs.2.2.1⟩
  have hwf2 : GridWF D (angSplitGridNat D grid).2 := by
    refine ⟨by rw [hg.2.1, hwf.1], fun c => ?_⟩
    have hc : c.val < grid.length := by rw [hwf.1]; exact c.isLt
    rw [hg.2.2.2 c.val hc]
    have hs := angSplitSliceNat_spec D (D - c.val) (grid.getD c.val []) (hwf.2 c).1 (hwf.2 c).2
    exact ⟨hs.2.1, hs.2.2.2.1⟩
  refine ⟨hwf1, hwf2, ?_, ?_⟩
  · intro hp10
    unfold evalB21
    refine Finset.sum_le_sum fun c _ => ?_
    have hcoefc : 0 ≤ ((Nat.choose D c.val : Nat) : ℝ) * p2 ^ c.val := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hcoefc
    have hc : c.val < grid.length := by rw [hwf.1]; exact c.isLt
    rw [slice_swap_sum D (D - c.val) bias _ (hwf.2 c).1 (hwf.2 c).2 p0 p1 u v,
        slice_swap_sum D (D - c.val) bias _ (hwf1.2 c).1 (hwf1.2 c).2 (p0 - p1) (2 * p1) u v]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcoefj : 0 ≤ ((Nat.choose D j.val : Nat) : ℝ) * u ^ j.val * v ^ (D - j.val) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hcoefj
    have hs := angSplitSliceNat_spec D (D - c.val) (grid.getD c.val []) (hwf.2 c).1 (hwf.2 c).2
    have hcol_eq : getColNat j.val ((angSplitGridNat D grid).1.getD c.val []) =
        (dc1DSplitNat (getColNat j.val (grid.getD c.val []))).1 := by
      have hdc_len : (dc1DSplitNat (getColNat j.val (grid.getD c.val []))).1.length = D - c.val + 1 :=
        (dc1DSplitNat_sound bias (D - c.val) _ (by rw [getColNat_length, (hwf.2 c).1]) hp1 hp0).1
      refine List.ext_getElem (by rw [getColNat_length, (hwf1.2 c).1, hdc_len]) fun i hi1 hi2 => ?_
      have hi : i < D - c.val + 1 := by rw [hdc_len] at hi2; exact hi2
      have h1 : (getColNat j.val ((angSplitGridNat D grid).1.getD c.val []))[i] =
          (getColNat j.val ((angSplitGridNat D grid).1.getD c.val [])).getD i 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
      have h2 : (dc1DSplitNat (getColNat j.val (grid.getD c.val []))).1[i] =
          (dc1DSplitNat (getColNat j.val (grid.getD c.val []))).1.getD i 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
      rw [h1, h2, getColNat_getD j.val _ i (by rw [(hwf1.2 c).1]; exact hi), hg.2.2.1 c.val hc]
      exact hs.2.2.2.2.1 ⟨i, hi⟩ j
    rw [hcol_eq]
    exact (dc1DSplitNat_sound bias (D - c.val) _ (by rw [getColNat_length, (hwf.2 c).1]) hp1 hp0).2.2.1 hp10
  · intro hp01
    unfold evalB21
    refine Finset.sum_le_sum fun c _ => ?_
    have hcoefc : 0 ≤ ((Nat.choose D c.val : Nat) : ℝ) * p2 ^ c.val := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hcoefc
    have hc : c.val < grid.length := by rw [hwf.1]; exact c.isLt
    rw [slice_swap_sum D (D - c.val) bias _ (hwf.2 c).1 (hwf.2 c).2 p0 p1 u v,
        slice_swap_sum D (D - c.val) bias _ (hwf2.2 c).1 (hwf2.2 c).2 (2 * p0) (p1 - p0) u v]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcoefj : 0 ≤ ((Nat.choose D j.val : Nat) : ℝ) * u ^ j.val * v ^ (D - j.val) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hcoefj
    have hs := angSplitSliceNat_spec D (D - c.val) (grid.getD c.val []) (hwf.2 c).1 (hwf.2 c).2
    have hcol_eq : getColNat j.val ((angSplitGridNat D grid).2.getD c.val []) =
        (dc1DSplitNat (getColNat j.val (grid.getD c.val []))).2 := by
      have hdc_len : (dc1DSplitNat (getColNat j.val (grid.getD c.val []))).2.length = D - c.val + 1 :=
        (dc1DSplitNat_sound bias (D - c.val) _ (by rw [getColNat_length, (hwf.2 c).1]) hp1 hp0).2.1
      refine List.ext_getElem (by rw [getColNat_length, (hwf2.2 c).1, hdc_len]) fun i hi1 hi2 => ?_
      have hi : i < D - c.val + 1 := by rw [hdc_len] at hi2; exact hi2
      have h1 : (getColNat j.val ((angSplitGridNat D grid).2.getD c.val []))[i] =
          (getColNat j.val ((angSplitGridNat D grid).2.getD c.val [])).getD i 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
      have h2 : (dc1DSplitNat (getColNat j.val (grid.getD c.val []))).2[i] =
          (dc1DSplitNat (getColNat j.val (grid.getD c.val []))).2.getD i 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
      rw [h1, h2, getColNat_getD j.val _ i (by rw [(hwf2.2 c).1]; exact hi), hg.2.2.2 c.val hc]
      exact hs.2.2.2.2.2 ⟨i, hi⟩ j
    rw [hcol_eq]
    exact (dc1DSplitNat_sound bias (D - c.val) _ (by rw [getColNat_length, (hwf.2 c).1]) hp1 hp0).2.2.2 hp01

/-! ### Helper Lemmas: `rotGridNat` -/

lemma rotGridNat_wf (D : Nat) (grid : List (List (List Nat))) (hwf : GridWF D grid) :
    GridWF D (rotGridNat D grid) := by
  refine ⟨by simp [rotGridNat, Nat.add_eq], fun c => ?_⟩
  have hgetC : (rotGridNat D grid).getD c.val [] = rotSliceNat D c.val grid := by
    rw [rotGridNat, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by simp [Nat.add_eq]; omega), Option.map_some, Option.getD_some]
  rw [hgetC]
  refine ⟨by simp [rotSliceNat, Nat.add_eq, Nat.sub_eq], fun t => ?_⟩
  have hgetT : (rotSliceNat D c.val grid).getD t.val [] =
      (grid.getD t.val []).getD (D - c.val - t.val) [] := by
    rw [rotSliceNat, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by simp [Nat.add_eq, Nat.sub_eq]; omega),
        Option.map_some, Option.getD_some]
    simp [Nat.sub_eq]
  rw [hgetT]
  have ht_lt : t.val < D + 1 := by omega
  have ha_lt : D - c.val - t.val < D - t.val + 1 := by omega
  exact (hwf.2 ⟨t.val, ht_lt⟩).2 ⟨D - c.val - t.val, ha_lt⟩

/-- Multinomial symmetry identity: `C(D, c) * C(D - c, t) = C(D, a) * C(D - a, c)`
    when `a + t + c = D`. -/
lemma choose_multinom_rot (D c t : Nat) (hct : c + t ≤ D) :
    Nat.choose D c * Nat.choose (D - c) t =
    Nat.choose D (D - c - t) * Nat.choose (D - (D - c - t)) c := by
  -- Direct factorial proof: multiply both sides by `(D-c-t)! * t! * c!`
  have hfac_pos : 0 < (D - c - t).factorial * t.factorial * c.factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hfac_pos
  have hL : Nat.choose D c * Nat.choose (D - c) t * ((D - c - t).factorial * t.factorial * c.factorial) =
      D.factorial := by
    have hA : Nat.choose (D - c) t * (t.factorial * (D - c - t).factorial) = (D - c).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (n := D - c) (k := t) (by omega)
      simpa [mul_assoc] using this
    have hB : Nat.choose D c * (c.factorial * (D - c).factorial) = D.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (n := D) (k := c) (by omega)
      simpa [mul_assoc] using this
    calc Nat.choose D c * Nat.choose (D - c) t * ((D - c - t).factorial * t.factorial * c.factorial)
        = Nat.choose D c * (c.factorial * (Nat.choose (D - c) t * (t.factorial * (D - c - t).factorial))) := by ring
      _ = Nat.choose D c * (c.factorial * (D - c).factorial) := by rw [hA]
      _ = D.factorial := hB
  have hR : Nat.choose D (D - c - t) * Nat.choose (D - (D - c - t)) c *
      ((D - c - t).factorial * t.factorial * c.factorial) = D.factorial := by
    have hA : Nat.choose (D - (D - c - t)) c * (c.factorial * t.factorial) = (D - (D - c - t)).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (n := D - (D - c - t)) (k := c) (by omega)
      have heq : D - (D - c - t) - c = t := by omega
      rw [heq] at this
      simpa [mul_assoc] using this
    have hB : Nat.choose D (D - c - t) * ((D - c - t).factorial * (D - (D - c - t)).factorial) = D.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (n := D) (k := D - c - t) (by omega)
      simpa [mul_assoc] using this
    calc Nat.choose D (D - c - t) * Nat.choose (D - (D - c - t)) c *
          ((D - c - t).factorial * t.factorial * c.factorial)
        = Nat.choose D (D - c - t) * ((D - c - t).factorial *
            (Nat.choose (D - (D - c - t)) c * (c.factorial * t.factorial))) := by ring
      _ = Nat.choose D (D - c - t) * ((D - c - t).factorial * (D - (D - c - t)).factorial) := by rw [hA]
      _ = D.factorial := hB
  rw [hL, hR]

theorem evalB21_rotGridNat (D bias : Nat) (grid : List (List (List Nat)))
    (p0 p1 p2 u v : ℝ) :
    evalB21 D bias (rotGridNat D grid) p1 p2 p0 u v =
    evalB21 D bias grid p0 p1 p2 u v := by
  unfold evalB21
  simp only [Finset.mul_sum]
  -- Rewrite both sides as sums over `{x : Fin (D+1) × Fin (D+1) // x.1.val + x.2.val ≤ D}`
  let S := (Finset.univ : Finset (Fin (D + 1) × Fin (D + 1))).filter (fun x => x.1.val + x.2.val ≤ D)
  have hLHS :
      (∑ c : Fin (D + 1), ∑ t : Fin (D - c.val + 1),
        ((Nat.choose D c.val : Nat) : ℝ) * p0 ^ c.val *
          (((Nat.choose (D - c.val) t.val : Nat) : ℝ) * p1 ^ (D - c.val - t.val) * p2 ^ t.val *
            evalB1R D (unbiasRow bias (((rotGridNat D grid).getD c.val []).getD t.val [])) u v)) =
      ∑ x ∈ S,
        ((Nat.choose D x.1.val : Nat) : ℝ) * ((Nat.choose (D - x.1.val) x.2.val : Nat) : ℝ) *
          p0 ^ x.1.val * p1 ^ (D - x.1.val - x.2.val) * p2 ^ x.2.val *
          evalB1R D (unbiasRow bias ((grid.getD x.2.val []).getD (D - x.1.val - x.2.val) [])) u v := by
    rw [← Fintype.sum_sigma (f := fun (p : Σ c : Fin (D + 1), Fin (D - c.val + 1)) =>
        ((Nat.choose D p.1.val : Nat) : ℝ) * p0 ^ p.1.val *
          (((Nat.choose (D - p.1.val) p.2.val : Nat) : ℝ) * p1 ^ (D - p.1.val - p.2.val) * p2 ^ p.2.val *
            evalB1R D (unbiasRow bias (((rotGridNat D grid).getD p.1.val []).getD p.2.val [])) u v))]
    refine Finset.sum_bij (fun (p : Σ c : Fin (D + 1), Fin (D - c.val + 1)) _ =>
        (p.1, ⟨p.2.val, by omega⟩)) ?_ ?_ ?_ ?_
    · intro p _; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro p1' _ p2' _ h
      have h1 : p1'.1 = p2'.1 := congrArg Prod.fst h
      have h2 : p1'.2.val = p2'.2.val := congrArg (fun q => q.2.val) h
      cases p1'; cases p2'; simp only at h1 h2; subst h1
      congr 1; exact Fin.ext h2
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨x.1, ⟨x.2.val, by omega⟩⟩, Finset.mem_univ _, by ext <;> rfl⟩
    · intro p _
      have hgetC : (rotGridNat D grid).getD p.1.val [] = rotSliceNat D p.1.val grid := by
        rw [rotGridNat, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (by simp [Nat.add_eq]; omega), Option.map_some, Option.getD_some]
      have hgetT : (rotSliceNat D p.1.val grid).getD p.2.val [] =
          (grid.getD p.2.val []).getD (D - p.1.val - p.2.val) [] := by
        rw [rotSliceNat, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (by simp [Nat.add_eq, Nat.sub_eq]; omega),
            Option.map_some, Option.getD_some]
        simp [Nat.sub_eq]
      rw [hgetC, hgetT]; ring
  have hRHS :
      (∑ c : Fin (D + 1), ∑ t : Fin (D - c.val + 1),
        ((Nat.choose D c.val : Nat) : ℝ) * p2 ^ c.val *
          (((Nat.choose (D - c.val) t.val : Nat) : ℝ) * p0 ^ (D - c.val - t.val) * p1 ^ t.val *
            evalB1R D (unbiasRow bias ((grid.getD c.val []).getD t.val [])) u v)) =
      ∑ x ∈ S,
        ((Nat.choose D x.1.val : Nat) : ℝ) * ((Nat.choose (D - x.1.val) x.2.val : Nat) : ℝ) *
          p2 ^ x.1.val * p0 ^ (D - x.1.val - x.2.val) * p1 ^ x.2.val *
          evalB1R D (unbiasRow bias ((grid.getD x.1.val []).getD x.2.val [])) u v := by
    rw [← Fintype.sum_sigma (f := fun (p : Σ c : Fin (D + 1), Fin (D - c.val + 1)) =>
        ((Nat.choose D p.1.val : Nat) : ℝ) * p2 ^ p.1.val *
          (((Nat.choose (D - p.1.val) p.2.val : Nat) : ℝ) * p0 ^ (D - p.1.val - p.2.val) * p1 ^ p.2.val *
            evalB1R D (unbiasRow bias ((grid.getD p.1.val []).getD p.2.val [])) u v))]
    refine Finset.sum_bij (fun (p : Σ c : Fin (D + 1), Fin (D - c.val + 1)) _ =>
        (p.1, ⟨p.2.val, by omega⟩)) ?_ ?_ ?_ ?_
    · intro p _; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro p1' _ p2' _ h
      have h1 : p1'.1 = p2'.1 := congrArg Prod.fst h
      have h2 : p1'.2.val = p2'.2.val := congrArg (fun q => q.2.val) h
      cases p1'; cases p2'; simp only at h1 h2; subst h1
      congr 1; exact Fin.ext h2
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨x.1, ⟨x.2.val, by omega⟩⟩, Finset.mem_univ _, by ext <;> rfl⟩
    · intro p _; ring
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun x hx =>
      (x.2, ⟨D - x.1.val - x.2.val, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega⟩)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
  · intro x1 hx1 x2 hx2 h
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    have h2 : x1.2 = x2.2 := congrArg Prod.fst h
    have h1v : D - x1.1.val - x1.2.val = D - x2.1.val - x2.2.val := congrArg (fun q => q.2.val) h
    have h2v : x1.2.val = x2.2.val := congrArg Fin.val h2
    have h1 : x1.1 = x2.1 := Fin.ext (by omega)
    exact Prod.ext h1 h2
  · intro y hy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨(⟨D - y.1.val - y.2.val, by omega⟩, y.1), ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · ext
      · rfl
      · simp; omega
  · intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hexp : D - x.2.val - (D - x.1.val - x.2.val) = x.1.val := by omega
    have hch : Nat.choose D x.1.val * Nat.choose (D - x.1.val) x.2.val =
        Nat.choose D x.2.val * Nat.choose (D - x.2.val) (D - x.1.val - x.2.val) := by
      have h1 := choose_multinom_rot D x.1.val x.2.val hx
      have h2 := choose_multinom_rot D (D - x.1.val - x.2.val) x.1.val (by omega)
      have ha : D - (D - x.1.val - x.2.val) - x.1.val = x.2.val := by omega
      rw [h1, h2, ha]
    have hchR : ((Nat.choose D x.1.val : Nat) : ℝ) * ((Nat.choose (D - x.1.val) x.2.val : Nat) : ℝ) =
        ((Nat.choose D x.2.val : Nat) : ℝ) * ((Nat.choose (D - x.2.val) (D - x.1.val - x.2.val) : Nat) : ℝ) := by
      exact_mod_cast hch
    rw [hexp]
    calc ((Nat.choose D x.1.val : Nat) : ℝ) * ((Nat.choose (D - x.1.val) x.2.val : Nat) : ℝ) *
          p0 ^ x.1.val * p1 ^ (D - x.1.val - x.2.val) * p2 ^ x.2.val *
          evalB1R D (unbiasRow bias ((grid.getD x.2.val []).getD (D - x.1.val - x.2.val) [])) u v
        = (((Nat.choose D x.1.val : Nat) : ℝ) * ((Nat.choose (D - x.1.val) x.2.val : Nat) : ℝ)) *
          (p0 ^ x.1.val * p1 ^ (D - x.1.val - x.2.val) * p2 ^ x.2.val *
            evalB1R D (unbiasRow bias ((grid.getD x.2.val []).getD (D - x.1.val - x.2.val) [])) u v) := by ring
      _ = (((Nat.choose D x.2.val : Nat) : ℝ) * ((Nat.choose (D - x.2.val) (D - x.1.val - x.2.val) : Nat) : ℝ)) *
          (p0 ^ x.1.val * p1 ^ (D - x.1.val - x.2.val) * p2 ^ x.2.val *
            evalB1R D (unbiasRow bias ((grid.getD x.2.val []).getD (D - x.1.val - x.2.val) [])) u v) := by rw [hchR]
      _ = _ := by ring

/-! ### Master Soundness Theorem for `checkBernTree` -/

/-- Master soundness theorem for the pure GMP-`Nat` 2D+1D Bernstein tree verifier! -/
theorem checkBernTree_sound (D bias : Nat) (allowPrune : Bool) :
    ∀ (tree : BernTree) (w0 w1 w2 denP uLo denU : Nat) (grid : List (List (List Nat))),
    GridWF D grid →
    0 < denP → 0 < denU →
    checkBernTree D bias allowPrune w0 w1 w2 denP uLo denU tree grid = true →
    ∀ {p0 p1 p2 u v : ℝ},
      0 ≤ p0 → 0 ≤ p1 → 0 ≤ p2 → p0 + p1 + p2 = 1 →
      0 ≤ u → 0 ≤ v → u + v = 1 →
      (allowPrune = true →
        3 * ((uLo : ℝ) + u) / (denU : ℝ) +
          (p0 * (w0 : ℝ) + p1 * (w1 : ℝ) + p2 * (w2 : ℝ)) / (denP : ℝ) < 3) →
      evalB21 D bias grid p0 p1 p2 u v < 0
  | .leafNeg, _, _, _, _, _, _, grid, hwf, _, _, hok,
      _, _, _, _, _, hp0, hp1, hp2, hp, hu, hv, huv, _ =>
    evalB21_neg_of_allGridLtNat D bias grid hwf hok hp0 hp1 hp2 hp hu hv huv
  | .leafPruned, w0, w1, w2, denP, uLo, denU, _, _, hdP, hdU, hok,
      p0, p1, p2, u, _, hp0, hp1, hp2, hp, hu, _, _, hlt => by
    cases allowPrune with
    | false => simp [checkBernTree] at hok
    | true =>
      simp only [checkBernTree, pruneOk, ↓reduceIte] at hok
      have hleN : 3 * (denU * denP) ≤ 3 * (uLo * denP) + Nat.min w0 (Nat.min w1 w2) * denU := by
        simpa [Nat.mul_eq, Nat.add_eq] using Nat.ble_eq.mp hok
      have hleR : (3 : ℝ) * ((denU : ℝ) * (denP : ℝ)) ≤
          3 * ((uLo : ℝ) * (denP : ℝ)) + ((Nat.min w0 (Nat.min w1 w2) : Nat) : ℝ) * (denU : ℝ) := by
        exact_mod_cast hleN
      have hdP_pos : (0 : ℝ) < (denP : ℝ) := by exact_mod_cast hdP
      have hdU_pos : (0 : ℝ) < (denU : ℝ) := by exact_mod_cast hdU
      have hm0 : ((Nat.min w0 (Nat.min w1 w2) : Nat) : ℝ) ≤ (w0 : ℝ) := by
        exact_mod_cast Nat.min_le_left w0 (Nat.min w1 w2)
      have hm1 : ((Nat.min w0 (Nat.min w1 w2) : Nat) : ℝ) ≤ (w1 : ℝ) := by
        exact_mod_cast le_trans (Nat.min_le_right w0 (Nat.min w1 w2)) (Nat.min_le_left w1 w2)
      have hm2 : ((Nat.min w0 (Nat.min w1 w2) : Nat) : ℝ) ≤ (w2 : ℝ) := by
        exact_mod_cast le_trans (Nat.min_le_right w0 (Nat.min w1 w2)) (Nat.min_le_right w1 w2)
      have hcomb : ((Nat.min w0 (Nat.min w1 w2) : Nat) : ℝ) ≤
          p0 * (w0 : ℝ) + p1 * (w1 : ℝ) + p2 * (w2 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hm0 hp0
        have := mul_le_mul_of_nonneg_left hm1 hp1
        have := mul_le_mul_of_nonneg_left hm2 hp2
        nlinarith
      have hlt' := hlt rfl
      have hmul : 3 * ((uLo : ℝ) + u) * (denP : ℝ) +
          (p0 * (w0 : ℝ) + p1 * (w1 : ℝ) + p2 * (w2 : ℝ)) * (denU : ℝ) <
          3 * ((denU : ℝ) * (denP : ℝ)) := by
        have h1 : (3 * ((uLo : ℝ) + u) / (denU : ℝ) +
            (p0 * (w0 : ℝ) + p1 * (w1 : ℝ) + p2 * (w2 : ℝ)) / (denP : ℝ)) * ((denU : ℝ) * (denP : ℝ)) <
            3 * ((denU : ℝ) * (denP : ℝ)) := by
          exact mul_lt_mul_of_pos_right hlt' (mul_pos hdU_pos hdP_pos)
        have h2 : (3 * ((uLo : ℝ) + u) / (denU : ℝ) +
            (p0 * (w0 : ℝ) + p1 * (w1 : ℝ) + p2 * (w2 : ℝ)) / (denP : ℝ)) * ((denU : ℝ) * (denP : ℝ)) =
            3 * ((uLo : ℝ) + u) * (denP : ℝ) +
            (p0 * (w0 : ℝ) + p1 * (w1 : ℝ) + p2 * (w2 : ℝ)) * (denU : ℝ) := by
          field_simp
        linarith
      nlinarith
  | .rot t, w0, w1, w2, denP, uLo, denU, grid, hwf, hdP, hdU, hok,
      p0, p1, p2, u, v, hp0, hp1, hp2, hp, hu, hv, huv, hlt => by
    simp only [checkBernTree] at hok
    rw [← evalB21_rotGridNat D bias grid p0 p1 p2 u v]
    refine checkBernTree_sound D bias allowPrune t w1 w2 w0 denP uLo denU (rotGridNat D grid)
      (rotGridNat_wf D grid hwf) hdP hdU hok hp1 hp2 hp0 (by linarith) hu hv huv ?_
    intro ha
    have hlt' := hlt ha
    have heq : p1 * (w1 : ℝ) + p2 * (w2 : ℝ) + p0 * (w0 : ℝ) =
        p0 * (w0 : ℝ) + p1 * (w1 : ℝ) + p2 * (w2 : ℝ) := by ring
    rw [heq]; exact hlt'
  | .splitRad l r, w0, w1, w2, denP, uLo, denU, grid, hwf, hdP, hdU, hok,
      p0, p1, p2, u, v, hp0, hp1, hp2, hp, hu, hv, huv, hlt => by
    simp only [checkBernTree] at hok
    cases hl : checkBernTree D bias allowPrune w0 w1 w2 denP (Nat.mul 2 uLo) (Nat.mul 2 denU) l (radSplitGridNat grid).1
    · rw [hl] at hok; simp at hok
    · rw [hl] at hok; simp only [↓reduceIte] at hok
      have hs := radSplitGridNat_sound D bias grid hwf hp0 hp1 hp2 hu hv
      have hd2 : 0 < Nat.mul 2 denU := by simp [Nat.mul_eq]; omega
      by_cases huv_le : u ≤ v
      · refine lt_of_le_of_lt (hs.2.2.1 huv_le) ?_
        refine checkBernTree_sound D bias allowPrune l w0 w1 w2 denP (Nat.mul 2 uLo) (Nat.mul 2 denU)
          (radSplitGridNat grid).1 hs.1 hdP hd2 hl hp0 hp1 hp2 hp (by linarith) (by linarith) (by linarith) ?_
        intro ha
        have hlt' := hlt ha
        have heq : 3 * (((Nat.mul 2 uLo : Nat) : ℝ) + 2 * u) / ((Nat.mul 2 denU : Nat) : ℝ) =
            3 * ((uLo : ℝ) + u) / (denU : ℝ) := by
          simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]
          have hdU_ne : (denU : ℝ) ≠ 0 := by exact_mod_cast hdU.ne'
          field_simp
        linarith
      · have hvu_le : v ≤ u := le_of_not_ge huv_le
        refine lt_of_le_of_lt (hs.2.2.2 hvu_le) ?_
        refine checkBernTree_sound D bias allowPrune r w0 w1 w2 denP
          (Nat.add (Nat.mul 2 uLo) 1) (Nat.mul 2 denU)
          (radSplitGridNat grid).2 hs.2.1 hdP hd2 hok hp0 hp1 hp2 hp (by linarith) (by linarith) (by linarith) ?_
        intro ha
        have hlt' := hlt ha
        have heq : 3 * (((Nat.add (Nat.mul 2 uLo) 1 : Nat) : ℝ) + (u - v)) / ((Nat.mul 2 denU : Nat) : ℝ) =
            3 * ((uLo : ℝ) + u) / (denU : ℝ) := by
          simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          have hdU_ne : (denU : ℝ) ≠ 0 := by exact_mod_cast hdU.ne'
          field_simp; linarith
        linarith
  | .splitE0 l r, w0, w1, w2, denP, uLo, denU, grid, hwf, hdP, hdU, hok,
      p0, p1, p2, u, v, hp0, hp1, hp2, hp, hu, hv, huv, hlt => by
    simp only [checkBernTree] at hok
    cases hl : checkBernTree D bias allowPrune (Nat.mul 2 w0) (Nat.add w0 w1) (Nat.mul 2 w2)
        (Nat.mul 2 denP) uLo denU l (angSplitGridNat D grid).1
    · rw [hl] at hok; simp at hok
    · rw [hl] at hok; simp only [↓reduceIte] at hok
      have hs := angSplitGridNat_sound D bias grid hwf hp0 hp1 hp2 hu hv
      have hd2 : 0 < Nat.mul 2 denP := by simp [Nat.mul_eq]; omega
      by_cases hp10 : p1 ≤ p0
      · refine lt_of_le_of_lt (hs.2.2.1 hp10) ?_
        refine checkBernTree_sound D bias allowPrune l (Nat.mul 2 w0) (Nat.add w0 w1) (Nat.mul 2 w2)
          (Nat.mul 2 denP) uLo denU (angSplitGridNat D grid).1 hs.1 hd2 hdU hl
          (by linarith) (by linarith) hp2 (by linarith) hu hv huv ?_
        intro ha
        have hlt' := hlt ha
        have heq : ((p0 - p1) * ((Nat.mul 2 w0 : Nat) : ℝ) + (2 * p1) * ((Nat.add w0 w1 : Nat) : ℝ) +
              p2 * ((Nat.mul 2 w2 : Nat) : ℝ)) / ((Nat.mul 2 denP : Nat) : ℝ) =
            (p0 * (w0 : ℝ) + p1 * (w1 : ℝ) + p2 * (w2 : ℝ)) / (denP : ℝ) := by
          simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          have hdP_ne : (denP : ℝ) ≠ 0 := by exact_mod_cast hdP.ne'
          field_simp; ring
        linarith
      · have hp01 : p0 ≤ p1 := le_of_not_ge hp10
        refine lt_of_le_of_lt (hs.2.2.2 hp01) ?_
        refine checkBernTree_sound D bias allowPrune r (Nat.add w0 w1) (Nat.mul 2 w1) (Nat.mul 2 w2)
          (Nat.mul 2 denP) uLo denU (angSplitGridNat D grid).2 hs.2.1 hd2 hdU hok
          (by linarith) (by linarith) hp2 (by linarith) hu hv huv ?_
        intro ha
        have hlt' := hlt ha
        have heq : ((2 * p0) * ((Nat.add w0 w1 : Nat) : ℝ) + (p1 - p0) * ((Nat.mul 2 w1 : Nat) : ℝ) +
              p2 * ((Nat.mul 2 w2 : Nat) : ℝ)) / ((Nat.mul 2 denP : Nat) : ℝ) =
            (p0 * (w0 : ℝ) + p1 * (w1 : ℝ) + p2 * (w2 : ℝ)) / (denP : ℝ) := by
          simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          have hdP_ne : (denP : ℝ) ≠ 0 := by exact_mod_cast hdP.ne'
          field_simp; ring
        linarith

/-- Convenient Boolean check for `GridWF D grid`. -/
def checkGridWF (D : Nat) (grid : List (List (List Nat))) : Bool :=
  Nat.beq grid.length (Nat.add D 1) &&
  (List.range (Nat.add D 1)).all fun c =>
    let sl := grid.getD c []
    Nat.beq sl.length (Nat.add (Nat.sub D c) 1) &&
    sl.all fun row => Nat.beq row.length (Nat.add D 1)

lemma checkGridWF_sound (D : Nat) (grid : List (List (List Nat)))
    (h : checkGridWF D grid = true) : GridWF D grid := by
  simp only [checkGridWF, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.sub_eq,
    List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun c => ?_⟩
  have hc := h.2 c.val c.isLt
  refine ⟨hc.1, fun t => ?_⟩
  have hmem : (grid.getD c.val []).getD t.val [] ∈ grid.getD c.val [] := by
    have ht : t.val < (grid.getD c.val []).length := by rw [hc.1]; exact t.isLt
    rw [List.getD_eq_getElem?_getD (l := grid.getD c.val []), List.getElem?_eq_getElem ht, Option.getD_some]
    exact List.getElem_mem ht
  exact hc.2 _ hmem


/-! ### Zero-Transpose Fast `angSplitGridFast` + Checkpointed Tree Helpers -/

def vecAdd : List Nat → List Nat → List Nat
  | a :: as, b :: bs => Nat.add a b :: vecAdd as bs
  | _, _ => []

def vecStep : List (List Nat) → List (List Nat)
  | [] => []
  | [_] => []
  | a :: b :: rest => vecAdd a b :: vecStep (b :: rest)

def lastRow : List (List Nat) → List Nat
  | [] => []
  | [x] => x
  | _ :: xs => lastRow xs

def vecGo : Nat → List (List Nat) → List (List Nat) → List (List Nat) → List (List Nat) × List (List Nat)
  | 0, _, accL, accR => (accL.reverse, accR)
  | k + 1, cur, accL, accR =>
    match vecStep cur with
    | [] => (accL.reverse, accR)
    | h :: t => vecGo k (h :: t) (h :: accL) (lastRow (h :: t) :: accR)

def normRow (k : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => ceilDivPow2 x k :: normRow k xs

def normSliceL (idx : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | r :: rs => normRow idx r :: normSliceL (Nat.add idx 1) rs

def normSliceR (d idx : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | r :: rs => normRow (Nat.sub d idx) r :: normSliceR d (Nat.add idx 1) rs

def angSplitSliceFast (sl : List (List Nat)) : List (List Nat) × List (List Nat) :=
  match sl with
  | [] => ([], [])
  | h :: t =>
    let d := t.length
    match vecGo d (h :: t) [h] [lastRow (h :: t)] with
    | (ls, rs) => (normSliceL 0 ls, normSliceR d 0 rs)

def angSplitGridFast : List (List (List Nat)) → List (List (List Nat)) × List (List (List Nat))
  | [] => ([], [])
  | sl :: rest =>
    match angSplitSliceFast sl, angSplitGridFast rest with
    | (l, r), (ls, rs) => (l :: ls, r :: rs)

private lemma vecAdd_length : ∀ (a b : List Nat) (n : Nat), a.length = n → b.length = n → (vecAdd a b).length = n
  | [], [], 0, _, _ => rfl
  | _ :: as, _ :: bs, n + 1, ha, hb => by
    simp only [vecAdd, List.length_cons] at ha hb ⊢
    exact congrArg Nat.succ (vecAdd_length as bs n (by omega) (by omega))
  | [], _ :: _, _, ha, hb => by simp at ha hb; omega
  | _ :: _, [], _, ha, hb => by simp at ha hb; omega

private lemma vecAdd_getD : ∀ (a b : List Nat) (n j : Nat), a.length = n → b.length = n → j < n →
    (vecAdd a b).getD j 0 = Nat.add (a.getD j 0) (b.getD j 0)
  | [], [], _, _, ha, _, hj => by simp at ha; omega
  | a :: as, b :: bs, n + 1, 0, _, _, _ => rfl
  | a :: as, b :: bs, n + 1, j + 1, ha, hb, hj => by
    simp only [vecAdd, List.getD_cons_succ]
    exact vecAdd_getD as bs n j (by simp at ha; omega) (by simp at hb; omega) (by omega)
  | [], _ :: _, _, _, ha, hb, _ => by simp at ha hb; omega
  | _ :: _, [], _, _, ha, hb, _ => by simp at ha hb; omega

private lemma vecStep_spec (n : Nat) : ∀ (sl : List (List Nat)), (∀ r ∈ sl, r.length = n) →
    (vecStep sl).length = sl.length - 1 ∧
    (∀ r ∈ vecStep sl, r.length = n) ∧
    (∀ j, j < n → getColNat j (vecStep sl) = dcStepN (getColNat j sl))
  | [], _ => ⟨rfl, fun _ h => by simp [vecStep] at h, fun _ _ => rfl⟩
  | [r], _ => ⟨rfl, fun _ h => by simp [vecStep] at h, fun _ _ => rfl⟩
  | a :: b :: rest, hall => by
    have ha : a.length = n := hall a List.mem_cons_self
    have hb : b.length = n := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
    have ih := vecStep_spec n (b :: rest) (fun r hr => hall r (List.mem_cons_of_mem _ hr))
    refine ⟨?_, ?_, ?_⟩
    · simp only [vecStep, List.length_cons, Nat.add_sub_cancel] at ih ⊢; omega
    · intro r hr
      simp only [vecStep, List.mem_cons] at hr
      rcases hr with rfl | hr'
      · exact vecAdd_length a b n ha hb
      · exact ih.2.1 r hr'
    · intro j hj
      simp only [vecStep, getColNat, dcStepN]
      rw [vecAdd_getD a b n j ha hb hj]
      congr 1
      exact ih.2.2 j hj

private lemma lastRow_spec (n : Nat) : ∀ (sl : List (List Nat)), sl ≠ [] → (∀ r ∈ sl, r.length = n) →
    (lastRow sl).length = n ∧ ∀ j, (lastRow sl).getD j 0 = lastN (getColNat j sl)
  | [], hne, _ => absurd rfl hne
  | [x], _, hall => ⟨hall x List.mem_cons_self, fun _ => rfl⟩
  | _ :: b :: rest, _, hall =>
    lastRow_spec n (b :: rest) (List.cons_ne_nil b rest) (fun r hr => hall r (List.mem_cons_of_mem _ hr))

private lemma getColNat_reverse (j : Nat) : ∀ (rs : List (List Nat)),
    getColNat j rs.reverse = (getColNat j rs).reverse
  | [] => rfl
  | r :: rs => by
    have hmap : ∀ l : List (List Nat), getColNat j l = l.map (fun x => x.getD j 0) := by
      intro l; induction l with | nil => rfl | cons x xs ih => simp [getColNat, ih]
    rw [hmap, hmap, List.map_reverse]

private lemma vecGo_spec (n : Nat) : ∀ (k : Nat) (cur accL accR : List (List Nat)),
    cur.length = k + 1 →
    (∀ r ∈ cur, r.length = n) → (∀ r ∈ accL, r.length = n) → (∀ r ∈ accR, r.length = n) →
    (∀ r ∈ (vecGo k cur accL accR).1, r.length = n) ∧
    (∀ r ∈ (vecGo k cur accL accR).2, r.length = n) ∧
    (∀ j, j < n →
      getColNat j (vecGo k cur accL accR).1 = (dcGoN k (getColNat j cur) (getColNat j accL) (getColNat j accR)).1 ∧
      getColNat j (vecGo k cur accL accR).2 = (dcGoN k (getColNat j cur) (getColNat j accL) (getColNat j accR)).2)
  | 0, cur, accL, accR, _, _, hL, hR =>
    ⟨fun r hr => hL r (List.mem_reverse.mp hr), hR, fun j _ => ⟨getColNat_reverse j accL, rfl⟩⟩
  | k + 1, cur, accL, accR, hlen, hcur, hL, hR => by
    have hst := vecStep_spec n cur hcur
    have hst_len : (vecStep cur).length = k + 1 := by rw [hst.1, hlen]; omega
    cases hvs : vecStep cur with
    | nil => rw [hvs] at hst_len; simp at hst_len
    | cons h t =>
      rw [hvs] at hst_len
      have hht : ∀ r ∈ h :: t, r.length = n := fun r hr => hst.2.1 r (hvs ▸ hr)
      have hlr := lastRow_spec n (h :: t) (List.cons_ne_nil h t) hht
      have hL' : ∀ r ∈ h :: accL, r.length = n := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hht r List.mem_cons_self
        · exact hL r hr'
      have hR' : ∀ r ∈ lastRow (h :: t) :: accR, r.length = n := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hlr.1
        · exact hR r hr'
      have ih := vecGo_spec n k (h :: t) (h :: accL) (lastRow (h :: t) :: accR) hst_len hht hL' hR'
      refine ⟨?_, ?_, ?_⟩
      · simpa [vecGo, hvs] using ih.1
      · simpa [vecGo, hvs] using ih.2.1
      · intro j hj
        have hcol := hst.2.2 j hj
        rw [hvs] at hcol
        have hcol' : dcStepN (getColNat j cur) = h.getD j 0 :: getColNat j t := by
          simpa [getColNat] using hcol.symm
        simp only [vecGo, hvs, dcGoN, hcol']
        have hlast : lastN (h.getD j 0 :: getColNat j t) = (lastRow (h :: t)).getD j 0 :=
          (hlr.2 j).symm
        rw [hlast]
        exact ih.2.2 j hj

private lemma normRow_spec (k n : Nat) : ∀ (row : List Nat), row.length = n →
    (normRow k row).length = n ∧ ∀ j, j < n → (normRow k row).getD j 0 = ceilDivPow2 (row.getD j 0) k
  | [], h => ⟨by simpa [normRow] using h, fun j hj => by simp at h; omega⟩
  | x :: xs, h => by
    cases n with
    | zero => simp at h
    | succ n' =>
      have ih := normRow_spec k n' xs (by simp at h; omega)
      refine ⟨by simp [normRow, ih.1], fun j hj => ?_⟩
      cases j with
      | zero => rfl
      | succ j' => exact ih.2 j' (by omega)

private lemma normSliceL_spec (n : Nat) : ∀ (idx : Nat) (sl : List (List Nat)), (∀ r ∈ sl, r.length = n) →
    (normSliceL idx sl).length = sl.length ∧
    (∀ r ∈ normSliceL idx sl, r.length = n) ∧
    (∀ j, j < n → getColNat j (normSliceL idx sl) = normL idx (getColNat j sl))
  | _, [], _ => ⟨rfl, fun _ h => by simp [normSliceL] at h, fun _ _ => rfl⟩
  | idx, r :: rs, hall => by
    have hr := normRow_spec idx n r (hall r List.mem_cons_self)
    have ih := normSliceL_spec n (Nat.add idx 1) rs (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    refine ⟨by simp [normSliceL, ih.1], fun x hx => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'; exact hr.1; exact ih.2.1 x hx'
    · simp only [normSliceL, getColNat, normL]
      rw [hr.2 j hj, ih.2.2 j hj]

private lemma normSliceR_spec (n d : Nat) : ∀ (idx : Nat) (sl : List (List Nat)), (∀ r ∈ sl, r.length = n) →
    (normSliceR d idx sl).length = sl.length ∧
    (∀ r ∈ normSliceR d idx sl, r.length = n) ∧
    (∀ j, j < n → getColNat j (normSliceR d idx sl) = normR d idx (getColNat j sl))
  | _, [], _ => ⟨rfl, fun _ h => by simp [normSliceR] at h, fun _ _ => rfl⟩
  | idx, r :: rs, hall => by
    have hr := normRow_spec (Nat.sub d idx) n r (hall r List.mem_cons_self)
    have ih := normSliceR_spec n d (Nat.add idx 1) rs (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    refine ⟨by simp [normSliceR, ih.1], fun x hx => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'; exact hr.1; exact ih.2.1 x hx'
    · simp only [normSliceR, getColNat, normR]
      rw [hr.2 j hj, ih.2.2 j hj]

private lemma list_eq_of_len_getD {α : Type*} [Inhabited α] (d : α) (l1 l2 : List α)
    (hlen : l1.length = l2.length) (hget : ∀ i, i < l1.length → l1.getD i d = l2.getD i d) :
    l1 = l2 := by
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have hg := hget i h1
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
       List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
       Option.getD_some, Option.getD_some] at hg

lemma angSplitSliceFast_eq (D : Nat) (sl : List (List Nat)) (hne : sl ≠ [])
    (hrows : ∀ r ∈ sl, r.length = D + 1) :
    angSplitSliceFast sl = angSplitSliceNat D sl := by
  cases sl with
  | nil => exact absurd rfl hne
  | cons h t =>
    set n := D + 1
    have hvg := vecGo_spec n t.length (h :: t) [h] [lastRow (h :: t)] rfl hrows
      (fun r hr => by simp at hr; subst hr; exact hrows r List.mem_cons_self)
      (fun r hr => by simp at hr; subst hr; exact (lastRow_spec n (h :: t) (List.cons_ne_nil h t) hrows).1)
    have hnl := normSliceL_spec n 0 (vecGo t.length (h :: t) [h] [lastRow (h :: t)]).1 hvg.1
    have hnr := normSliceR_spec n t.length 0 (vecGo t.length (h :: t) [h] [lastRow (h :: t)]).2 hvg.2.1
    have hrad_len : ∀ j, j < n →
        ((radSplitSliceNat (transposeNat (Nat.add D 1) (h :: t))).1.getD j [] =
          (dc1DSplitNat (getColNat j (h :: t))).1) ∧
        ((radSplitSliceNat (transposeNat (Nat.add D 1) (h :: t))).2.getD j [] =
          (dc1DSplitNat (getColNat j (h :: t))).2) := by
      have hrad_getD : ∀ (cols : List (List Nat)) (j : Nat), j < cols.length →
          (radSplitSliceNat cols).1.getD j [] = (dc1DSplitNat (cols.getD j [])).1 ∧
          (radSplitSliceNat cols).2.getD j [] = (dc1DSplitNat (cols.getD j [])).2 := by
        intro cols
        induction cols with
        | nil => intro j hj; simp at hj
        | cons c cs ih =>
          intro j hj
          cases j with
          | zero => simp [radSplitSliceNat]
          | succ j' =>
            simp only [radSplitSliceNat, List.getD_cons_succ]
            exact ih j' (by simp at hj; omega)
      intro j hj
      have htr_len : (transposeNat (Nat.add D 1) (h :: t)).length = n := by
        simp [transposeNat, n, Nat.add_eq]
      have htr_get : (transposeNat (Nat.add D 1) (h :: t)).getD j [] = getColNat j (h :: t) := by
        unfold transposeNat
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (by simpa [n, Nat.add_eq] using hj), Option.map_some, Option.getD_some]
      have hrg := hrad_getD (transposeNat (Nat.add D 1) (h :: t)) j (by rw [htr_len]; exact hj)
      rwa [htr_get] at hrg
    have hdc_eq : ∀ j, j < n →
        getColNat j (angSplitSliceFast (h :: t)).1 = (dc1DSplitNat (getColNat j (h :: t))).1 ∧
        getColNat j (angSplitSliceFast (h :: t)).2 = (dc1DSplitNat (getColNat j (h :: t))).2 := by
      intro j hj
      have hgj := hvg.2.2 j hj
      have hlr := (lastRow_spec n (h :: t) (List.cons_ne_nil h t) hrows).2 j
      have hlen_col : (getColNat j t).length = t.length := getColNat_length j t
      simp only [angSplitSliceFast, dc1DSplitNat, getColNat, hlen_col]
      rw [hnl.2.2 j hj, hnr.2.2 j hj, hgj.1, hgj.2]
      simp only [getColNat] at hlr ⊢; rw [hlr]; exact ⟨rfl, rfl⟩
    have hlen1 : (angSplitSliceFast (h :: t)).1.length = (h :: t).length := by
      have hcol0 := (hdc_eq 0 (by omega)).1
      have h1 := getColNat_length 0 (angSplitSliceFast (h :: t)).1
      rw [hcol0] at h1
      have hdc_len := (dc1DSplitNat_sound 0 t.length (getColNat 0 (h :: t)) (by rw [getColNat_length]; rfl)
        (u := 0) (v := 0) le_rfl le_rfl).1
      simpa using h1.symm.trans hdc_len
    have hlen2 : (angSplitSliceFast (h :: t)).2.length = (h :: t).length := by
      have hcol0 := (hdc_eq 0 (by omega)).2
      have h1 := getColNat_length 0 (angSplitSliceFast (h :: t)).2
      rw [hcol0] at h1
      have hdc_len := (dc1DSplitNat_sound 0 t.length (getColNat 0 (h :: t)) (by rw [getColNat_length]; rfl)
        (u := 0) (v := 0) le_rfl le_rfl).2.1
      simpa using h1.symm.trans hdc_len
    have hrad_lens : (radSplitSliceNat (transposeNat (Nat.add D 1) (h :: t))).1.length = n ∧
        (radSplitSliceNat (transposeNat (Nat.add D 1) (h :: t))).2.length = n := by
      have hl : ∀ cs : List (List Nat), (radSplitSliceNat cs).1.length = cs.length ∧
          (radSplitSliceNat cs).2.length = cs.length := by
        intro cs; induction cs with | nil => exact ⟨rfl, rfl⟩ | cons c cs ih => simp [radSplitSliceNat, ih.1, ih.2]
      have htr : (transposeNat (Nat.add D 1) (h :: t)).length = n := by simp [transposeNat, n, Nat.add_eq]
      rw [← htr]; exact hl _
    refine Prod.ext ?_ ?_
    · refine list_eq_of_len_getD [] _ _ (by simp [angSplitSliceNat, transposeNat, hlen1]) fun i hi => ?_
      have hi' : i < (h :: t).length := by rwa [hlen1] at hi
      have hrow_len : ((angSplitSliceFast (h :: t)).1.getD i []).length = n := by
        have hmem : (angSplitSliceFast (h :: t)).1.getD i [] ∈ (angSplitSliceFast (h :: t)).1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
        exact hnl.2.1 _ hmem
      have hrhs_get : (angSplitSliceNat D (h :: t)).1.getD i [] =
          getColNat i (radSplitSliceNat (transposeNat (Nat.add D 1) (h :: t))).1 := by
        simp only [angSplitSliceNat, transposeNat]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi', Option.map_some, Option.getD_some]
      rw [hrhs_get]
      refine list_eq_of_len_getD 0 _ _ (by rw [hrow_len, getColNat_length, hrad_lens.1]) fun j hj => ?_
      have hj' : j < n := by rwa [hrow_len] at hj
      rw [getColNat_getD i _ j (by rw [hrad_lens.1]; exact hj'), (hrad_len j hj').1, ← (hdc_eq j hj').1,
          getColNat_getD j _ i hi]
    · refine list_eq_of_len_getD [] _ _ (by simp [angSplitSliceNat, transposeNat, hlen2]) fun i hi => ?_
      have hi' : i < (h :: t).length := by rwa [hlen2] at hi
      have hrow_len : ((angSplitSliceFast (h :: t)).2.getD i []).length = n := by
        have hmem : (angSplitSliceFast (h :: t)).2.getD i [] ∈ (angSplitSliceFast (h :: t)).2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
        exact hnr.2.1 _ hmem
      have hrhs_get : (angSplitSliceNat D (h :: t)).2.getD i [] =
          getColNat i (radSplitSliceNat (transposeNat (Nat.add D 1) (h :: t))).2 := by
        simp only [angSplitSliceNat, transposeNat]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi', Option.map_some, Option.getD_some]
      rw [hrhs_get]
      refine list_eq_of_len_getD 0 _ _ (by rw [hrow_len, getColNat_length, hrad_lens.2]) fun j hj => ?_
      have hj' : j < n := by rwa [hrow_len] at hj
      rw [getColNat_getD i _ j (by rw [hrad_lens.2]; exact hj'), (hrad_len j hj').2, ← (hdc_eq j hj').2,
          getColNat_getD j _ i hi]

lemma angSplitGridFast_eq (D : Nat) (grid : List (List (List Nat))) (hwf : GridWF D grid) :
    angSplitGridFast grid = angSplitGridNat D grid := by
  have hgo : ∀ (gs : List (List (List Nat))),
      (∀ sl ∈ gs, sl ≠ [] ∧ ∀ r ∈ sl, r.length = D + 1) →
      angSplitGridFast gs = angSplitGridNat D gs := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons sl rest ih =>
      intro hall
      have hsl := hall sl List.mem_cons_self
      simp only [angSplitGridFast, angSplitGridNat, angSplitSliceFast_eq D sl hsl.1 hsl.2,
        ih (fun s hs => hall s (List.mem_cons_of_mem _ hs))]
  refine hgo grid fun sl hsl => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hsl
  have hc' : c < D + 1 := by rwa [hwf.1] at hc
  have hget : grid.getD c [] = grid[c] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  have hlen : grid[c].length = D - c + 1 := by rw [← hget]; exact (hwf.2 ⟨c, hc'⟩).1
  refine ⟨by intro hemp; rw [hemp] at hlen; simp at hlen, fun r hr => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hr
  have ht' : t < D - c + 1 := by rwa [hlen] at ht
  have hget2 : (grid.getD c []).getD t [] = grid[c][t] := by
    rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
  rw [← hget2]; exact (hwf.2 ⟨c, hc'⟩).2 ⟨t, ht'⟩

/-- Fast non-pruned `BernTree` checker using zero-transpose `angSplitGridFast`. -/
def checkBernTreeFast (D bias : Nat) : BernTree → List (List (List Nat)) → Bool
  | .leafNeg, grid => allGridLtNat bias grid
  | .leafPruned, _ => false
  | .rot t, grid => checkBernTreeFast D bias t (rotGridNat D grid)
  | .splitRad l r, grid =>
    match radSplitGridNat grid with
    | (gL, gR) => if checkBernTreeFast D bias l gL then checkBernTreeFast D bias r gR else false
  | .splitE0 l r, grid =>
    match angSplitGridFast grid with
    | (gL, gR) => if checkBernTreeFast D bias l gL then checkBernTreeFast D bias r gR else false

/-- `GridNeg D bias grid`: the 2D+1D Bernstein polynomial of `grid` is strictly negative on `Δ₂ × Δ₁`. -/
def GridNeg (D bias : Nat) (grid : List (List (List Nat))) : Prop :=
  ∀ (p0 p1 p2 u v : ℝ),
    0 ≤ p0 → 0 ≤ p1 → 0 ≤ p2 → p0 + p1 + p2 = 1 →
    0 ≤ u → 0 ≤ v → u + v = 1 →
    evalB21 D bias grid p0 p1 p2 u v < 0

theorem checkBernTreeFast_sound (D bias : Nat) :
    ∀ (tree : BernTree) (grid : List (List (List Nat))),
      GridWF D grid → checkBernTreeFast D bias tree grid = true → GridNeg D bias grid
  | .leafNeg, grid, hwf, hok => by
    intro p0 p1 p2 u v hp0 hp1 hp2 hp hu hv huv
    exact evalB21_neg_of_allGridLtNat D bias grid hwf hok hp0 hp1 hp2 hp hu hv huv
  | .leafPruned, _, _, hok => by simp [checkBernTreeFast] at hok
  | .rot t, grid, hwf, hok => by
    intro p0 p1 p2 u v hp0 hp1 hp2 hp hu hv huv
    rw [← evalB21_rotGridNat D bias grid p0 p1 p2 u v]
    exact checkBernTreeFast_sound D bias t (rotGridNat D grid) (rotGridNat_wf D grid hwf) hok p1 p2 p0 u v
      hp1 hp2 hp0 (by linarith) hu hv huv
  | .splitRad l r, grid, hwf, hok => by
    intro p0 p1 p2 u v hp0 hp1 hp2 hp hu hv huv
    simp only [checkBernTreeFast] at hok
    cases hl : checkBernTreeFast D bias l (radSplitGridNat grid).1
    · rw [hl] at hok; simp at hok
    · rw [hl] at hok; simp only [↓reduceIte] at hok
      have hs := radSplitGridNat_sound D bias grid hwf hp0 hp1 hp2 hu hv
      by_cases huv_le : u ≤ v
      · exact lt_of_le_of_lt (hs.2.2.1 huv_le)
          (checkBernTreeFast_sound D bias l _ hs.1 hl p0 p1 p2 (2 * u) (v - u) hp0 hp1 hp2 hp (by linarith) (by linarith) (by linarith))
      · exact lt_of_le_of_lt (hs.2.2.2 (le_of_not_ge huv_le))
          (checkBernTreeFast_sound D bias r _ hs.2.1 hok p0 p1 p2 (u - v) (2 * v) hp0 hp1 hp2 hp (by linarith) (by linarith) (by linarith))
  | .splitE0 l r, grid, hwf, hok => by
    intro p0 p1 p2 u v hp0 hp1 hp2 hp hu hv huv
    simp only [checkBernTreeFast, angSplitGridFast_eq D grid hwf] at hok
    cases hl : checkBernTreeFast D bias l (angSplitGridNat D grid).1
    · rw [hl] at hok; simp at hok
    · rw [hl] at hok; simp only [↓reduceIte] at hok
      have hs := angSplitGridNat_sound D bias grid hwf hp0 hp1 hp2 hu hv
      by_cases hp10 : p1 ≤ p0
      · exact lt_of_le_of_lt (hs.2.2.1 hp10)
          (checkBernTreeFast_sound D bias l _ hs.1 hl (p0 - p1) (2 * p1) p2 u v (by linarith) (by linarith) hp2 (by linarith) hu hv huv)
      · exact lt_of_le_of_lt (hs.2.2.2 (le_of_not_ge hp10))
          (checkBernTreeFast_sound D bias r _ hs.2.1 hok (2 * p0) (p1 - p0) p2 u v (by linarith) (by linarith) hp2 (by linarith) hu hv huv)

lemma gridNeg_of_rot_eq (D bias : Nat) (g g' : List (List (List Nat)))
    (heq : rotGridNat D g = g') (hneg : GridNeg D bias g') : GridNeg D bias g := by
  intro p0 p1 p2 u v hp0 hp1 hp2 hp hu hv huv
  rw [← evalB21_rotGridNat D bias g p0 p1 p2 u v, heq]
  exact hneg p1 p2 p0 u v hp1 hp2 hp0 (by linarith) hu hv huv

lemma gridNeg_of_splitRad_eq (D bias : Nat) (g gL gR : List (List (List Nat)))
    (hwf : GridWF D g) (heq : radSplitGridNat g = (gL, gR))
    (hL : GridNeg D bias gL) (hR : GridNeg D bias gR) : GridNeg D bias g := by
  intro p0 p1 p2 u v hp0 hp1 hp2 hp hu hv huv
  have hs := radSplitGridNat_sound D bias g hwf hp0 hp1 hp2 hu hv
  rw [heq] at hs
  by_cases huv_le : u ≤ v
  · exact lt_of_le_of_lt (hs.2.2.1 huv_le) (hL p0 p1 p2 (2 * u) (v - u) hp0 hp1 hp2 hp (by linarith) (by linarith) (by linarith))
  · exact lt_of_le_of_lt (hs.2.2.2 (le_of_not_ge huv_le)) (hR p0 p1 p2 (u - v) (2 * v) hp0 hp1 hp2 hp (by linarith) (by linarith) (by linarith))

lemma gridNeg_of_splitE0_eq (D bias : Nat) (g gL gR : List (List (List Nat)))
    (hwf : GridWF D g) (heq : angSplitGridFast g = (gL, gR))
    (hL : GridNeg D bias gL) (hR : GridNeg D bias gR) : GridNeg D bias g := by
  intro p0 p1 p2 u v hp0 hp1 hp2 hp hu hv huv
  have hs := angSplitGridNat_sound D bias g hwf hp0 hp1 hp2 hu hv
  rw [← angSplitGridFast_eq D g hwf, heq] at hs
  by_cases hp10 : p1 ≤ p0
  · exact lt_of_le_of_lt (hs.2.2.1 hp10) (hL (p0 - p1) (2 * p1) p2 u v (by linarith) (by linarith) hp2 (by linarith) hu hv huv)
  · exact lt_of_le_of_lt (hs.2.2.2 (le_of_not_ge hp10)) (hR (2 * p0) (p1 - p0) p2 u v (by linarith) (by linarith) hp2 (by linarith) hu hv huv)

end Tet
