/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Tet.CholeskyNat
public import Tet.GramCore
public import Tet.BernBridge
public import Tet.WitnessData

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tet.Chart2Core

Exact zero-split 3D-simplex negativity framework for Chart 2
(`0 ≤ y2 ≤ y1 ≤ y0 ≤ 21/10`, `21/5 ≤ y0 + y1 + y2`):
- Represents the Chart-2 polytope as the exact 3D simplex with vertices
  `V0 = (21/10, 21/10, 21/10)`, `V1 = (7/5, 7/5, 7/5)`, `V2 = (21/10, 21/10, 0)`, `V3 = (21/10, 21/20, 21/20)`
  (corresponding in order to barycentric coordinates `λ0, λ1, λ2, λ3`).
- Five pure 1D-binomial exact re-indexing stages (`H → M1 → M2 → M3 → M4a → G`) prove that
  EVERY ONE of the `5,456` degree-30 monomial coefficients of `20^30 * P_monom_scaled(y(λ))`
  in `(λ0, λ1, λ2, λ3)` is strictly negative (`≤ -1`).

Zero `native_decide`, zero floating-point arithmetic, zero `sorry`, zero de Casteljau splits!
-/

@[expose] public section

namespace Tet

open scoped BigOperators

/-! ### O(1) Literal Power Tables (`k ≤ 30`) & Summation Helpers -/

def pow2Tbl31 : List Nat := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824]
def pow3Tbl31 : List Nat := [1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441, 1594323, 4782969, 14348907, 43046721, 129140163, 387420489, 1162261467, 3486784401, 10460353203, 31381059609, 94143178827, 282429536481, 847288609443, 2541865828329, 7625597484987, 22876792454961, 68630377364883, 205891132094649]
def pow4Tbl31 : List Nat := [1, 4, 16, 64, 256, 1024, 4096, 16384, 65536, 262144, 1048576, 4194304, 16777216, 67108864, 268435456, 1073741824, 4294967296, 17179869184, 68719476736, 274877906944, 1099511627776, 4398046511104, 17592186044416, 70368744177664, 281474976710656, 1125899906842624, 4503599627370496, 18014398509481984, 72057594037927936, 288230376151711744, 1152921504606846976]
def pow6Tbl31 : List Nat := [1, 6, 36, 216, 1296, 7776, 46656, 279936, 1679616, 10077696, 60466176, 362797056, 2176782336, 13060694016, 78364164096, 470184984576, 2821109907456, 16926659444736, 101559956668416, 609359740010496, 3656158440062976, 21936950640377856, 131621703842267136, 789730223053602816, 4738381338321616896, 28430288029929701376, 170581728179578208256, 1023490369077469249536, 6140942214464815497216, 36845653286788892983296, 221073919720733357899776]
def pow7Tbl31 : List Nat := [1, 7, 49, 343, 2401, 16807, 117649, 823543, 5764801, 40353607, 282475249, 1977326743, 13841287201, 96889010407, 678223072849, 4747561509943, 33232930569601, 232630513987207, 1628413597910449, 11398895185373143, 79792266297612001, 558545864083284007, 3909821048582988049, 27368747340080916343, 191581231380566414401, 1341068619663964900807, 9387480337647754305649, 65712362363534280139543, 459986536544739960976801, 3219905755813179726837607, 22539340290692258087863249]
def pow20Tbl31 : List Nat := [1, 20, 400, 8000, 160000, 3200000, 64000000, 1280000000, 25600000000, 512000000000, 10240000000000, 204800000000000, 4096000000000000, 81920000000000000, 1638400000000000000, 32768000000000000000, 655360000000000000000, 13107200000000000000000, 262144000000000000000000, 5242880000000000000000000, 104857600000000000000000000, 2097152000000000000000000000, 41943040000000000000000000000, 838860800000000000000000000000, 16777216000000000000000000000000, 335544320000000000000000000000000, 6710886400000000000000000000000000, 134217728000000000000000000000000000, 2684354560000000000000000000000000000, 53687091200000000000000000000000000000, 1073741824000000000000000000000000000000]

private lemma powTbl_eq (b : Nat) (tbl : List Nat) (h : tbl = (List.range 31).map (fun k => b ^ k))
    (k : Nat) (hk : k ≤ 30) : tbl.getD k 0 = b ^ k := by
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega), Option.map_some, Option.getD_some]

private theorem pow2Tbl31_list : pow2Tbl31 = (List.range 31).map (fun k => 2 ^ k) := rfl
private theorem pow3Tbl31_list : pow3Tbl31 = (List.range 31).map (fun k => 3 ^ k) := rfl
private theorem pow4Tbl31_list : pow4Tbl31 = (List.range 31).map (fun k => 4 ^ k) := rfl
private theorem pow6Tbl31_list : pow6Tbl31 = (List.range 31).map (fun k => 6 ^ k) := rfl
private theorem pow7Tbl31_list : pow7Tbl31 = (List.range 31).map (fun k => 7 ^ k) := rfl
private theorem pow20Tbl31_list : pow20Tbl31 = (List.range 31).map (fun k => 20 ^ k) := rfl

lemma pow2Tbl31_getD (k : Nat) (hk : k ≤ 30) : pow2Tbl31.getD k 0 = 2 ^ k := powTbl_eq 2 _ pow2Tbl31_list k hk
lemma pow3Tbl31_getD (k : Nat) (hk : k ≤ 30) : pow3Tbl31.getD k 0 = 3 ^ k := powTbl_eq 3 _ pow3Tbl31_list k hk
lemma pow4Tbl31_getD (k : Nat) (hk : k ≤ 30) : pow4Tbl31.getD k 0 = 4 ^ k := powTbl_eq 4 _ pow4Tbl31_list k hk
lemma pow6Tbl31_getD (k : Nat) (hk : k ≤ 30) : pow6Tbl31.getD k 0 = 6 ^ k := powTbl_eq 6 _ pow6Tbl31_list k hk
lemma pow7Tbl31_getD (k : Nat) (hk : k ≤ 30) : pow7Tbl31.getD k 0 = 7 ^ k := powTbl_eq 7 _ pow7Tbl31_list k hk
lemma pow20Tbl31_getD (k : Nat) (hk : k ≤ 30) : pow20Tbl31.getD k 0 = 20 ^ k := powTbl_eq 20 _ pow20Tbl31_list k hk

private lemma sum_range_shift_ind (a k N : Nat) (hN : a + k < N) (f : Nat → ℝ) :
    (∑ q ∈ Finset.range (k + 1), f (a + q)) =
      ∑ m ∈ Finset.range N, if a ≤ m ∧ m ≤ a + k then f m else 0 := by
  have h1 : (∑ m ∈ Finset.range N, if a ≤ m ∧ m ≤ a + k then f m else 0) =
      ∑ m ∈ Finset.Ico a (a + k + 1), f m := by
    rw [← Finset.sum_subset (show Finset.Ico a (a + k + 1) ⊆ Finset.range N by
      intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_Ico] at hx
      have : a ≤ x ∧ x ≤ a + k := by omega
      simp [this]
    · intro x _ hnm
      simp only [Finset.mem_Ico] at hnm
      have : ¬(a ≤ x ∧ x ≤ a + k) := by omega
      simp [this]
  rw [h1]
  refine Finset.sum_bij (fun q _ => a + q) ?_ ?_ ?_ ?_
  · intro q hq; simp only [Finset.mem_range, Finset.mem_Ico] at hq ⊢; omega
  · intro q1 _ q2 _ heq; omega
  · intro m hm; simp only [Finset.mem_Ico] at hm
    exact ⟨m - a, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

private lemma sum_tri_comm (N : Nat) (f : Nat → Nat → ℝ) :
    (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i), f i j) =
      ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1 - j), f i j := by
  let g : Nat → Nat → ℝ := fun i j => if i + j ≤ N then f i j else 0
  have hL : (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i), f i j) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), g i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_subset (Finset.range_mono (by omega : N + 1 - i ≤ N + 1))]
    · refine Finset.sum_congr rfl fun j hj => by simp [g, show i + j ≤ N by have := Finset.mem_range.mp hj; omega]
    · intro j _ hnm; simp [g, show ¬(i + j ≤ N) by intro h; exact hnm (Finset.mem_range.mpr (by omega))]
  have hR : (∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1 - j), f i j) =
      ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1), g i j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_subset (Finset.range_mono (by omega : N + 1 - j ≤ N + 1))]
    · refine Finset.sum_congr rfl fun i hi => by simp [g, show i + j ≤ N by have := Finset.mem_range.mp hi; omega]
    · intro i _ hnm; simp [g, show ¬(i + j ≤ N) by intro h; exact hnm (Finset.mem_range.mpr (by omega))]
  rw [hL, hR, Finset.sum_comm]

/-- Clean accumulator loop adding `body (start + i)` for `i = 0, ..., cnt - 1`. -/
def snatLoop (body : Nat → SNat) : Nat → Nat → SNat → SNat
  | 0, _, acc => acc
  | cnt + 1, start, acc => snatLoop body cnt (Nat.add start 1) (snatAdd acc (body start))

private lemma snatLoop_toReal (body : Nat → SNat) :
    ∀ (cnt start : Nat) (acc : SNat),
      (snatLoop body cnt start acc).toReal =
      acc.toReal + ∑ i ∈ Finset.range cnt, (body (start + i)).toReal
  | 0, _, acc => by simp [snatLoop]
  | cnt + 1, start, acc => by
    simp only [snatLoop, Nat.add_eq]
    rw [snatLoop_toReal body cnt (start + 1) (snatAdd acc (body start)), snatAdd_toReal, Finset.sum_range_succ']
    have hsh : ∀ i ∈ Finset.range cnt, (body (start + 1 + i)).toReal = (body (start + (i + 1))).toReal :=
      fun i _ => by congr 2; omega
    rw [Finset.sum_congr rfl hsh, Nat.add_zero]; ring

private lemma snat_p0_toReal : (SNat.p 0).toReal = 0 := by simp [SNat.toReal]

def getTri (A : List (List SNat)) (i j : Nat) : SNat :=
  (A.getD i []).getD j (.p 0)

def isNegSNat : SNat → Bool
  | .m (.succ _) => true
  | _ => false

lemma isNegSNat_sound (x : SNat) (h : isNegSNat x = true) : x.toReal ≤ -1 := by
  cases x with
  | p _ => simp [isNegSNat] at h
  | m n =>
    cases n with
    | zero => simp [isNegSNat] at h
    | succ k =>
      simp only [SNat.toReal, Nat.cast_succ]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith

def snatEqC2 (a b : SNat) : Bool :=
  match snatAdd a (snatNeg b) with
  | .p 0 => true
  | .m 0 => true
  | _ => false

lemma snatEqC2_sound (a b : SNat) (h : snatEqC2 a b = true) : a.toReal = b.toReal := by
  unfold snatEqC2 at h
  have hsub : (snatAdd a (snatNeg b)).toReal = a.toReal - b.toReal := by
    rw [snatAdd_toReal, snatNeg_toReal]; ring
  cases hval : snatAdd a (snatNeg b) with
  | p n =>
    rw [hval] at h
    cases n with
    | zero =>
      rw [hval, snat_p0_toReal] at hsub
      linarith
    | succ _ => simp at h
  | m n =>
    rw [hval] at h
    cases n with
    | zero =>
      have hm0 : (SNat.m 0).toReal = 0 := by simp [SNat.toReal]
      rw [hval, hm0] at hsub
      linarith
    | succ _ => simp at h

/-! ### Stage 1: `flatMonoms → H[d][j0][j2]` (`d ∈ 0..15`, `j0 + j2 ≤ 2*d`) -/

def sumH (d j0 j2 : Nat) (ts : List (SNat × Nat × Nat × Nat)) : SNat :=
  let rec go : List (SNat × Nat × Nat × Nat) → SNat → SNat
    | [], acc => acc
    | (c, a, b, k) :: rest, acc =>
      let deg := Nat.add (Nat.add a b) k
      if Nat.beq deg d then
        let a2 := Nat.mul 2 a
        let ab2 := Nat.mul 2 (Nat.add a b)
        let j1 := Nat.sub (Nat.sub (Nat.mul 2 d) j0) j2
        if Nat.ble j2 a2 && Nat.ble j1 (Nat.sub ab2 j2) then
          let w := Nat.mul (Nat.mul (pow7Tbl31.getD (Nat.mul 2 d) 0) (pow20Tbl31.getD (Nat.sub 30 (Nat.mul 2 d)) 0))
                           (Nat.mul (choose30 a2 j2) (choose30 (Nat.sub ab2 j2) j1))
          go rest (snatAdd acc (snatScaleN w c))
        else go rest acc
      else go rest acc
  go ts (.p 0)

def checkHSliceWith (d : Nat) (tsDeg : List (SNat × Nat × Nat × Nat)) (Hd : List (List SNat)) : Bool :=
  let d2 := Nat.mul 2 d
  (List.range (Nat.add d2 1)).all fun j0 =>
    (List.range (Nat.add (Nat.sub d2 j0) 1)).all fun j2 =>
      snatEqC2 (sumH d j0 j2 tsDeg) (getTri Hd j0 j2)

noncomputable def checkHSlice (d : Nat) (Hd : List (List SNat)) : Bool :=
  let d2 := Nat.mul 2 d
  (List.range (Nat.add d2 1)).all fun j0 =>
    (List.range (Nat.add (Nat.sub d2 j0) 1)).all fun j2 =>
      snatEqC2 (sumH d j0 j2 flatMonoms) (getTri Hd j0 j2)

private lemma sumH_go_filterDeg (d j0 j2 : Nat) :
    ∀ (ts : List (SNat × Nat × Nat × Nat)) (acc : SNat),
      sumH.go d j0 j2 (filterDeg d ts) acc = sumH.go d j0 j2 ts acc
  | [], _ => rfl
  | (c, a, b, k) :: rest, acc => by
    simp only [filterDeg, List.filter_cons, sumH.go]
    cases hb : Nat.beq (Nat.add (Nat.add a b) k) d with
    | true =>
      simp only [↓reduceIte, sumH.go, hb]
      split_ifs <;> exact sumH_go_filterDeg d j0 j2 rest _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact sumH_go_filterDeg d j0 j2 rest acc

lemma checkHSlice_of_filtered (d : Nat) (tsDeg : List (SNat × Nat × Nat × Nat)) (Hd : List (List SNat))
    (hfilt : filterDeg d flatMonoms = tsDeg) (hok : checkHSliceWith d tsDeg Hd = true) :
    checkHSlice d Hd = true := by
  have heq : ∀ j0 j2, sumH d j0 j2 flatMonoms = sumH d j0 j2 tsDeg := by
    intro j0 j2; rw [← hfilt]; unfold sumH; exact (sumH_go_filterDeg d j0 j2 flatMonoms (.p 0)).symm
  simpa only [checkHSlice, checkHSliceWith, heq] using hok

private lemma sumH_go_toReal (d j0 j2 : Nat) (hd : d ≤ 15) (hj : j0 + j2 ≤ 2 * d) :
    ∀ (ts : List (SNat × Nat × Nat × Nat)) (acc : SNat),
      (sumH.go d j0 j2 ts acc).toReal = acc.toReal +
        (ts.map fun (c, a, b, k) =>
          if a + b + k = d ∧ j2 ≤ 2 * a ∧ (2 * d - j0 - j2) ≤ 2 * (a + b) - j2 then
            c.toReal * ((7 : ℝ) ^ (2 * d) * (20 : ℝ) ^ (30 - 2 * d)) *
              ((Nat.choose (2 * a) j2 : Nat) : ℝ) *
              ((Nat.choose (2 * (a + b) - j2) (2 * d - j0 - j2) : Nat) : ℝ)
          else 0).sum
  | [], acc => by simp [sumH.go]
  | (c, a, b, k) :: rest, acc => by
    simp only [sumH.go, List.map_cons, List.sum_cons, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    by_cases hdeg : a + b + k = d
    · have hbeq : Nat.beq (a + b + k) d = true := Nat.beq_eq.mpr hdeg
      simp only [hbeq, ↓reduceIte]
      by_cases hcond : j2 ≤ 2 * a ∧ 2 * d - j0 - j2 ≤ 2 * (a + b) - j2
      · have hb1 : Nat.ble j2 (2 * a) = true := Nat.ble_eq.mpr hcond.1
        have hb2 : Nat.ble (2 * d - j0 - j2) (2 * (a + b) - j2) = true := Nat.ble_eq.mpr hcond.2
        simp only [hb1, hb2, Bool.and_self, ↓reduceIte]
        rw [sumH_go_toReal d j0 j2 hd hj rest, snatAdd_toReal, snatScaleN_toReal]
        rw [pow7Tbl31_getD (2 * d) (by omega), pow20Tbl31_getD (30 - 2 * d) (by omega),
            choose30_eq_choose (2 * a) j2 (by omega), choose30_eq_choose (2 * (a + b) - j2) _ (by omega)]
        simp only [hdeg, hcond.1, hcond.2, and_self, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
      · have hbf : (Nat.ble j2 (2 * a) && Nat.ble (2 * d - j0 - j2) (2 * (a + b) - j2)) = false := by
          cases h1 : Nat.ble j2 (2 * a) <;> cases h2 : Nat.ble (2 * d - j0 - j2) (2 * (a + b) - j2) <;> simp
          exact hcond ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2⟩
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hnc : ¬(a + b + k = d ∧ j2 ≤ 2 * a ∧ 2 * d - j0 - j2 ≤ 2 * (a + b) - j2) := fun h => hcond ⟨h.2.1, h.2.2⟩
        simp only [hnc, ↓reduceIte, zero_add]
        exact sumH_go_toReal d j0 j2 hd hj rest acc
    · have hbf : Nat.beq (a + b + k) d = false := by
        cases hc : Nat.beq (a + b + k) d
        · rfl
        · exact absurd (Nat.beq_eq.mp hc) hdeg
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hnc : ¬(a + b + k = d ∧ j2 ≤ 2 * a ∧ 2 * d - j0 - j2 ≤ 2 * (a + b) - j2) := fun h => hdeg h.1
      simp only [hnc, ↓reduceIte, zero_add]
      exact sumH_go_toReal d j0 j2 hd hj rest acc

private lemma expand_ABC_monom (a b k : Nat) (A B C : ℝ) :
    (A + B + C) ^ (2 * a) * (A + B) ^ (2 * b) * A ^ (2 * k) =
      ∑ j0 ∈ Finset.range (2 * (a + b + k) + 1),
        ∑ j2 ∈ Finset.range (2 * (a + b + k) + 1 - j0),
          (if j2 ≤ 2 * a ∧ 2 * (a + b + k) - j0 - j2 ≤ 2 * (a + b) - j2 then
            ((Nat.choose (2 * a) j2 : Nat) : ℝ) *
            ((Nat.choose (2 * (a + b) - j2) (2 * (a + b + k) - j0 - j2) : Nat) : ℝ)
          else 0) * A ^ j0 * B ^ (2 * (a + b + k) - j0 - j2) * C ^ j2 := by
  set d := a + b + k
  have h1 : (A + B + C) ^ (2 * a) * (A + B) ^ (2 * b) * A ^ (2 * k) =
      ∑ j2 ∈ Finset.range (2 * a + 1),
        ((Nat.choose (2 * a) j2 : Nat) : ℝ) * C ^ j2 * ((A + B) ^ (2 * (a + b) - j2) * A ^ (2 * k)) := by
    rw [show A + B + C = C + (A + B) by ring, add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j2 hj2 => ?_
    have hj2' : j2 ≤ 2 * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
    have hexp : 2 * a - j2 + 2 * b = 2 * (a + b) - j2 := by omega
    rw [show C ^ j2 * (A + B) ^ (2 * a - j2) * ↑(Nat.choose (2 * a) j2) * (A + B) ^ (2 * b) * A ^ (2 * k) =
        ↑(Nat.choose (2 * a) j2) * C ^ j2 * (((A + B) ^ (2 * a - j2) * (A + B) ^ (2 * b)) * A ^ (2 * k)) by ring]
    rw [← pow_add, hexp]
  have h2 : ∀ j2 ∈ Finset.range (2 * a + 1),
      ((Nat.choose (2 * a) j2 : Nat) : ℝ) * C ^ j2 * ((A + B) ^ (2 * (a + b) - j2) * A ^ (2 * k)) =
      ∑ j1 ∈ Finset.range (2 * (a + b) - j2 + 1),
        ((Nat.choose (2 * a) j2 : Nat) : ℝ) * ((Nat.choose (2 * (a + b) - j2) j1 : Nat) : ℝ) *
          A ^ (2 * d - j1 - j2) * B ^ j1 * C ^ j2 := by
    intro j2 hj2
    have hj2' : j2 ≤ 2 * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
    rw [show A + B = B + A by ring, add_pow, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j1 hj1 => ?_
    have hj1' : j1 ≤ 2 * (a + b) - j2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
    have hexp : 2 * (a + b) - j2 - j1 + 2 * k = 2 * d - j1 - j2 := by omega
    rw [show ↑(Nat.choose (2 * a) j2) * C ^ j2 * (B ^ j1 * A ^ (2 * (a + b) - j2 - j1) * ↑(Nat.choose (2 * (a + b) - j2) j1) * A ^ (2 * k)) =
        ↑(Nat.choose (2 * a) j2) * ↑(Nat.choose (2 * (a + b) - j2) j1) * (A ^ (2 * (a + b) - j2 - j1) * A ^ (2 * k)) * B ^ j1 * C ^ j2 by ring]
    rw [← pow_add, hexp]
  rw [h1, Finset.sum_congr rfl h2]
  rw [sum_tri_comm (2 * d) (fun j0 j2 =>
    (if j2 ≤ 2 * a ∧ 2 * d - j0 - j2 ≤ 2 * (a + b) - j2 then
      ((Nat.choose (2 * a) j2 : Nat) : ℝ) * ((Nat.choose (2 * (a + b) - j2) (2 * d - j0 - j2) : Nat) : ℝ)
    else 0) * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2)]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * a + 1 ≤ 2 * d + 1))]
  · refine Finset.sum_congr rfl fun j2 hj2 => ?_
    have hj2' : j2 ≤ 2 * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
    symm
    rw [← Finset.sum_range_reflect (fun j0 =>
      (if j2 ≤ 2 * a ∧ 2 * d - j0 - j2 ≤ 2 * (a + b) - j2 then
        ((Nat.choose (2 * a) j2 : Nat) : ℝ) * ((Nat.choose (2 * (a + b) - j2) (2 * d - j0 - j2) : Nat) : ℝ)
      else 0) * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2) (2 * d + 1 - j2)]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * (a + b) - j2 + 1 ≤ 2 * d + 1 - j2))]
    · refine Finset.sum_congr rfl fun j1 hj1 => ?_
      have hj1' : j1 ≤ 2 * (a + b) - j2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
      have h1' : 2 * d + 1 - j2 - 1 - j1 = 2 * d - j1 - j2 := by omega
      have h2' : 2 * d - (2 * d - j1 - j2) - j2 = j1 := by omega
      rw [h1', h2']
      simp only [hj2', hj1', and_self, ↓reduceIte]
    · intro j1 hj1 hnm
      have hj1_le : j1 ≤ 2 * d - j2 := by have := Finset.mem_range.mp hj1; omega
      have hj1_gt : 2 * (a + b) - j2 < j1 := by by_contra hle; exact hnm (Finset.mem_range.mpr (by omega))
      have h1' : 2 * d + 1 - j2 - 1 - j1 = 2 * d - j1 - j2 := by omega
      have h2' : 2 * d - (2 * d - j1 - j2) - j2 = j1 := by omega
      rw [h1', h2']
      have hnc : ¬(j2 ≤ 2 * a ∧ j1 ≤ 2 * (a + b) - j2) := by omega
      simp only [hnc, ↓reduceIte]; ring
  · intro j2 _ hnm
    have hgt : 2 * a < j2 := by by_contra hle; exact hnm (Finset.mem_range.mpr (by omega))
    refine Finset.sum_eq_zero fun j0 _ => ?_
    have hnc : ¬(j2 ≤ 2 * a ∧ 2 * d - j0 - j2 ≤ 2 * (a + b) - j2) := by omega
    simp only [hnc, ↓reduceIte]; ring

theorem stage1_H_sound (H : List (List (List SNat))) (hH : ∀ d ∈ Finset.range 16, checkHSlice d (H.getD d []) = true)
    (A B C W l2 : ℝ) (hWl2 : W + l2 = 1) :
    ∑ d ∈ Finset.range 16, (W + l2) ^ (30 - 2 * d) *
      ∑ j0 ∈ Finset.range (2 * d + 1), ∑ j2 ∈ Finset.range (2 * d + 1 - j0),
        (getTri (H.getD d []) j0 j2).toReal * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2 =
    (flatMonoms.map fun (c, a, b, k) =>
      c.toReal * (7 : ℝ) ^ (2 * (a + b + k)) * (20 : ℝ) ^ (30 - 2 * (a + b + k)) *
        ((A + B + C) ^ (2 * a) * (A + B) ^ (2 * b) * A ^ (2 * k))).sum := by
  have hget : ∀ d ∈ Finset.range 16, ∀ j0 ∈ Finset.range (2 * d + 1), ∀ j2 ∈ Finset.range (2 * d + 1 - j0),
      (getTri (H.getD d []) j0 j2).toReal = (sumH d j0 j2 flatMonoms).toReal := by
    intro d hd j0 hj0 j2 hj2
    have hchk := hH d hd
    simp only [checkHSlice, List.all_eq_true, List.mem_range, Nat.mul_eq, Nat.add_eq, Nat.sub_eq] at hchk
    have hj0' : j0 < 2 * d + 1 := Finset.mem_range.mp hj0
    have hj2' : j2 < 2 * d - j0 + 1 := by have := Finset.mem_range.mp hj2; omega
    exact (snatEqC2_sound _ _ (hchk j0 hj0' j2 hj2')).symm
  have hLHS :
      (∑ d ∈ Finset.range 16, (W + l2) ^ (30 - 2 * d) *
        ∑ j0 ∈ Finset.range (2 * d + 1), ∑ j2 ∈ Finset.range (2 * d + 1 - j0),
          (getTri (H.getD d []) j0 j2).toReal * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2) =
      ∑ d ∈ Finset.range 16, ∑ j0 ∈ Finset.range (2 * d + 1), ∑ j2 ∈ Finset.range (2 * d + 1 - j0),
        (sumH d j0 j2 flatMonoms).toReal * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hWl2, one_pow, one_mul]
    refine Finset.sum_congr rfl fun j0 hj0 => Finset.sum_congr rfl fun j2 hj2 => ?_
    rw [hget d hd j0 hj0 j2 hj2]
  rw [hLHS]
  let termH : Nat → Nat → Nat → (SNat × Nat × Nat × Nat) → ℝ := fun d j0 j2 t =>
    if t.2.1 + t.2.2.1 + t.2.2.2 = d ∧ j2 ≤ 2 * t.2.1 ∧ 2 * d - j0 - j2 ≤ 2 * (t.2.1 + t.2.2.1) - j2 then
      t.1.toReal * ((7 : ℝ) ^ (2 * d) * (20 : ℝ) ^ (30 - 2 * d)) *
        ((Nat.choose (2 * t.2.1) j2 : Nat) : ℝ) *
        ((Nat.choose (2 * (t.2.1 + t.2.2.1) - j2) (2 * d - j0 - j2) : Nat) : ℝ)
    else 0
  have hsumH_eq : ∀ (ts : List (SNat × Nat × Nat × Nat)) (d j0 j2 : Nat),
      d < 16 → j0 + j2 ≤ 2 * d → (sumH d j0 j2 ts).toReal = (ts.map (termH d j0 j2)).sum := by
    intro ts d j0 j2 hd hj
    unfold sumH
    rw [sumH_go_toReal d j0 j2 (by omega) hj ts (.p 0), snat_p0_toReal, zero_add]
  have hlist : ∀ (ts : List (SNat × Nat × Nat × Nat)), (∀ t ∈ ts, t.2.1 + t.2.2.1 + t.2.2.2 ≤ 15) →
      (∑ d ∈ Finset.range 16, ∑ j0 ∈ Finset.range (2 * d + 1), ∑ j2 ∈ Finset.range (2 * d + 1 - j0),
        (ts.map (termH d j0 j2)).sum * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2) =
      (ts.map fun (c, a, b, k) =>
        c.toReal * (7 : ℝ) ^ (2 * (a + b + k)) * (20 : ℝ) ^ (30 - 2 * (a + b + k)) *
          ((A + B + C) ^ (2 * a) * (A + B) ^ (2 * b) * A ^ (2 * k))).sum := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons t rest ih =>
      rcases t with ⟨c, a, b, k⟩
      have habk : a + b + k ≤ 15 := hts (c, a, b, k) List.mem_cons_self
      rw [List.map_cons, List.sum_cons, ← ih (fun s hs => hts s (List.mem_cons_of_mem _ hs))]
      have hsplit : ∀ d ∈ Finset.range 16, ∀ j0 ∈ Finset.range (2 * d + 1), ∀ j2 ∈ Finset.range (2 * d + 1 - j0),
          (((c, a, b, k) :: rest).map (termH d j0 j2)).sum * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2 =
          (termH d j0 j2 (c, a, b, k) * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2) +
          ((rest.map (termH d j0 j2)).sum * A ^ j0 * B ^ (2 * d - j0 - j2) * C ^ j2) := by
        intro d _ j0 _ j2 _
        rw [List.map_cons, List.sum_cons]; ring
      rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun j0 hj0 =>
          Finset.sum_congr rfl fun j2 hj2 => hsplit d hd j0 hj0 j2 hj2]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (a + b + k)]
      · rw [expand_ABC_monom a b k A B C, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j0 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j2 _ => ?_
        simp only [termH]
        by_cases h2 : j2 ≤ 2 * a ∧ 2 * (a + b + k) - j0 - j2 ≤ 2 * (a + b) - j2
        · have h1 : a + b + k = a + b + k ∧ j2 ≤ 2 * a ∧ 2 * (a + b + k) - j0 - j2 ≤ 2 * (a + b) - j2 := ⟨rfl, h2.1, h2.2⟩
          simp only [h1, and_self, ↓reduceIte]; ring
        · split_ifs <;> first | (exfalso; tauto) | ring
      · intro d _ hne
        refine Finset.sum_eq_zero fun j0 _ => Finset.sum_eq_zero fun j2 _ => ?_
        have hnc : ¬(a + b + k = d ∧ j2 ≤ 2 * a ∧ 2 * d - j0 - j2 ≤ 2 * (a + b) - j2) := fun h => hne h.1.symm
        simp only [termH]; simp only [hnc, ↓reduceIte]; ring
      · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
  rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun j0 hj0 =>
      Finset.sum_congr rfl fun j2 hj2 => by
        rw [hsumH_eq flatMonoms d j0 j2 (Finset.mem_range.mp hd) (by have := Finset.mem_range.mp hj2; omega)]]
  exact hlist flatMonoms flatMonoms_deg15

/-! ### Stage 2: `H → M1[m]` (`m ∈ 0..30`, `rem = 30 - m`) -/

def sumM1 (H : List (List (List SNat))) (m j0 j2 : Nat) : SNat :=
  let rec go (d : Nat) (acc : SNat) : List (List (List SNat)) → SNat
    | [] => acc
    | Hd :: rest =>
      let d2 := Nat.mul 2 d
      if Nat.ble (Nat.add j0 j2) d2 && Nat.ble d2 (Nat.add (Nat.add m j0) j2) then
        let j1 := Nat.sub (Nat.sub d2 j0) j2
        let q := Nat.sub m j1
        let w := Nat.mul (pow6Tbl31.getD j1 0) (choose30 (Nat.sub 30 d2) q)
        go (Nat.add d 1) (snatAdd acc (snatScaleN w (getTri Hd j0 j2))) rest
      else go (Nat.add d 1) acc rest
  go 0 (.p 0) H

def checkM1Slice (H : List (List (List SNat))) (m : Nat) (M1m : List (List SNat)) : Bool :=
  let rem := Nat.sub 30 m
  (List.range (Nat.add rem 1)).all fun j0 =>
    (List.range (Nat.add (Nat.sub rem j0) 1)).all fun j2 =>
      snatEqC2 (sumM1 H m j0 j2) (getTri M1m j0 j2)

private lemma sumM1_go_toReal (m j0 j2 : Nat) (hmj : m + j0 + j2 ≤ 30) :
    ∀ (d0 : Nat) (ls : List (List (List SNat))) (acc : SNat), d0 + ls.length ≤ 16 →
      (sumM1.go m j0 j2 d0 acc ls).toReal = acc.toReal +
        ∑ k ∈ Finset.range ls.length,
          (if j0 + j2 ≤ 2 * (d0 + k) ∧ 2 * (d0 + k) ≤ m + j0 + j2 then
            (getTri (ls.getD k []) j0 j2).toReal * (6 : ℝ) ^ (2 * (d0 + k) - j0 - j2) *
              ((Nat.choose (30 - 2 * (d0 + k)) (m - (2 * (d0 + k) - j0 - j2)) : Nat) : ℝ)
          else 0)
  | _, [], acc, _ => by simp [sumM1.go]
  | d0, Hd :: rest, acc, hlen => by
    simp only [sumM1.go, List.length_cons, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
    rw [Finset.sum_range_succ']
    have hrest : (d0 + 1) + rest.length ≤ 16 := by simp only [List.length_cons] at hlen; omega
    have hshift : ∀ k ∈ Finset.range rest.length,
        (if j0 + j2 ≤ 2 * (d0 + (k + 1)) ∧ 2 * (d0 + (k + 1)) ≤ m + j0 + j2 then
          (getTri ((Hd :: rest).getD (k + 1) []) j0 j2).toReal * (6 : ℝ) ^ (2 * (d0 + (k + 1)) - j0 - j2) *
            ((Nat.choose (30 - 2 * (d0 + (k + 1))) (m - (2 * (d0 + (k + 1)) - j0 - j2)) : Nat) : ℝ)
        else 0) =
        (if j0 + j2 ≤ 2 * (d0 + 1 + k) ∧ 2 * (d0 + 1 + k) ≤ m + j0 + j2 then
          (getTri (rest.getD k []) j0 j2).toReal * (6 : ℝ) ^ (2 * (d0 + 1 + k) - j0 - j2) *
            ((Nat.choose (30 - 2 * (d0 + 1 + k)) (m - (2 * (d0 + 1 + k) - j0 - j2)) : Nat) : ℝ)
        else 0) := by
      intro k _; simp only [List.getD_cons_succ, show d0 + (k + 1) = d0 + 1 + k by omega]
    rw [Finset.sum_congr rfl hshift]
    by_cases hcond : j0 + j2 ≤ 2 * d0 ∧ 2 * d0 ≤ m + j0 + j2
    · have hb1 : Nat.ble (j0 + j2) (2 * d0) = true := Nat.ble_eq.mpr hcond.1
      have hb2 : Nat.ble (2 * d0) (m + j0 + j2) = true := Nat.ble_eq.mpr hcond.2
      simp only [hb1, hb2, Bool.and_self, ↓reduceIte]
      rw [sumM1_go_toReal m j0 j2 hmj (d0 + 1) rest _ hrest, snatAdd_toReal, snatScaleN_toReal]
      have hd0 : d0 ≤ 15 := by simp only [List.length_cons] at hlen; omega
      rw [pow6Tbl31_getD _ (by omega), choose30_eq_choose _ _ (by omega)]
      simp only [Nat.add_zero, hcond.1, hcond.2, and_self, ↓reduceIte, List.getD_cons_zero,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    · have hbf : (Nat.ble (j0 + j2) (2 * d0) && Nat.ble (2 * d0) (m + j0 + j2)) = false := by
        cases h1 : Nat.ble (j0 + j2) (2 * d0) <;> cases h2 : Nat.ble (2 * d0) (m + j0 + j2) <;> simp
        exact hcond ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2⟩
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [sumM1_go_toReal m j0 j2 hmj (d0 + 1) rest acc hrest]
      simp only [hcond, ↓reduceIte, add_zero]

theorem stage2_M1_sound (H : List (List (List SNat))) (hHlen : H.length = 16)
    (M1 : Nat → List (List SNat)) (hM1 : ∀ m ∈ Finset.range 31, checkM1Slice H m (M1 m) = true)
    (A C W l2 : ℝ) :
    ∑ d ∈ Finset.range 16, (W + l2) ^ (30 - 2 * d) *
      ∑ j0 ∈ Finset.range (2 * d + 1), ∑ j2 ∈ Finset.range (2 * d + 1 - j0),
        (getTri (H.getD d []) j0 j2).toReal * A ^ j0 * (6 * l2) ^ (2 * d - j0 - j2) * C ^ j2 =
    ∑ m ∈ Finset.range 31, l2 ^ m *
      ∑ j0 ∈ Finset.range (31 - m), ∑ j2 ∈ Finset.range (31 - m - j0),
        (getTri (M1 m) j0 j2).toReal * A ^ j0 * C ^ j2 * W ^ (30 - m - j0 - j2) := by
  let F : Nat → Nat → Nat → Nat → ℝ := fun d j0 j2 m =>
    if j0 + j2 ≤ 2 * d ∧ 2 * d ≤ m + j0 + j2 ∧ m + j0 + j2 ≤ 30 then
      (getTri (H.getD d []) j0 j2).toReal * (6 : ℝ) ^ (2 * d - j0 - j2) *
        ((Nat.choose (30 - 2 * d) (m - (2 * d - j0 - j2)) : Nat) : ℝ) *
        l2 ^ m * A ^ j0 * C ^ j2 * W ^ (30 - m - j0 - j2)
    else 0
  have hLHS :
      (∑ d ∈ Finset.range 16, (W + l2) ^ (30 - 2 * d) *
        ∑ j0 ∈ Finset.range (2 * d + 1), ∑ j2 ∈ Finset.range (2 * d + 1 - j0),
          (getTri (H.getD d []) j0 j2).toReal * A ^ j0 * (6 * l2) ^ (2 * d - j0 - j2) * C ^ j2) =
      ∑ d ∈ Finset.range 16, ∑ j0 ∈ Finset.range 31, ∑ j2 ∈ Finset.range 31, ∑ m ∈ Finset.range 31, F d j0 j2 m := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd15 : d ≤ 15 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : 2 * d + 1 ≤ 31))]
    · refine Finset.sum_congr rfl fun j0 hj0 => ?_
      have hj0' : j0 ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj0)
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : 2 * d + 1 - j0 ≤ 31))]
      · refine Finset.sum_congr rfl fun j2 hj2 => ?_
        have hj2' : j0 + j2 ≤ 2 * d := by have := Finset.mem_range.mp hj2; omega
        rw [show W + l2 = l2 + W by ring, add_pow, Finset.sum_mul]
        set j1 := 2 * d - j0 - j2
        have hsh := sum_range_shift_ind j1 (30 - 2 * d) 31 (by omega) (fun m =>
          (getTri (H.getD d []) j0 j2).toReal * (6 : ℝ) ^ j1 *
            ((Nat.choose (30 - 2 * d) (m - j1) : Nat) : ℝ) *
            l2 ^ m * A ^ j0 * C ^ j2 * W ^ (30 - m - j0 - j2))
        have hterm : (∑ q ∈ Finset.range (30 - 2 * d + 1),
            l2 ^ q * W ^ (30 - 2 * d - q) * ↑(Nat.choose (30 - 2 * d) q) *
              ((getTri (H.getD d []) j0 j2).toReal * A ^ j0 * (6 * l2) ^ j1 * C ^ j2)) =
            ∑ q ∈ Finset.range (30 - 2 * d + 1),
              (getTri (H.getD d []) j0 j2).toReal * (6 : ℝ) ^ j1 *
                ((Nat.choose (30 - 2 * d) ((j1 + q) - j1) : Nat) : ℝ) *
                l2 ^ (j1 + q) * A ^ j0 * C ^ j2 * W ^ (30 - (j1 + q) - j0 - j2) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq' : q ≤ 30 - 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          rw [Nat.add_sub_cancel_left, mul_pow, pow_add, show 30 - (j1 + q) - j0 - j2 = 30 - 2 * d - q by omega]
          ring
        rw [hterm, hsh]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [F, j1]
        split_ifs <;> first | rfl | omega
      · intro j2 _ hnm
        refine Finset.sum_eq_zero fun m _ => ?_
        have hnc : ¬(j0 + j2 ≤ 2 * d ∧ 2 * d ≤ m + j0 + j2 ∧ m + j0 + j2 ≤ 30) := by
          intro h; exact hnm (Finset.mem_range.mpr (by omega))
        simp only [F]; simp only [hnc, ↓reduceIte]
    · intro j0 _ hnm
      refine Finset.sum_eq_zero fun j2 _ => Finset.sum_eq_zero fun m _ => ?_
      have hnc : ¬(j0 + j2 ≤ 2 * d ∧ 2 * d ≤ m + j0 + j2 ∧ m + j0 + j2 ≤ 30) := by
        intro h; exact hnm (Finset.mem_range.mpr (by omega))
      simp only [F]; simp only [hnc, ↓reduceIte]
  have hRHS :
      (∑ m ∈ Finset.range 31, l2 ^ m *
        ∑ j0 ∈ Finset.range (31 - m), ∑ j2 ∈ Finset.range (31 - m - j0),
          (getTri (M1 m) j0 j2).toReal * A ^ j0 * C ^ j2 * W ^ (30 - m - j0 - j2)) =
      ∑ m ∈ Finset.range 31, ∑ j0 ∈ Finset.range 31, ∑ j2 ∈ Finset.range 31, ∑ d ∈ Finset.range 16, F d j0 j2 m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ 30 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hchk := hM1 m hm
    simp only [checkM1Slice, List.all_eq_true, List.mem_range, Nat.add_eq, Nat.sub_eq] at hchk
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : 31 - m ≤ 31))]
    · refine Finset.sum_congr rfl fun j0 hj0 => ?_
      have hj0' : j0 ≤ 30 - m := by have := Finset.mem_range.mp hj0; omega
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : 31 - m - j0 ≤ 31))]
      · refine Finset.sum_congr rfl fun j2 hj2 => ?_
        have hj2' : m + j0 + j2 ≤ 30 := by have := Finset.mem_range.mp hj2; omega
        have heq := (snatEqC2_sound _ _ (hchk j0 (by omega) j2 (by omega))).symm
        rw [heq]; unfold sumM1
        have hgo := sumM1_go_toReal m j0 j2 hj2' 0 H (.p 0) (by omega)
        rw [snat_p0_toReal, zero_add, hHlen] at hgo
        rw [hgo, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [F, Nat.zero_add]
        split_ifs <;> first | (exfalso; omega) | ring
      · intro j2 _ hnm
        refine Finset.sum_eq_zero fun d _ => ?_
        have hnc : ¬(j0 + j2 ≤ 2 * d ∧ 2 * d ≤ m + j0 + j2 ∧ m + j0 + j2 ≤ 30) := by
          intro h; exact hnm (Finset.mem_range.mpr (by omega))
        simp only [F]; simp only [hnc, ↓reduceIte]
    · intro j0 _ hnm
      refine Finset.sum_eq_zero fun j2 _ => Finset.sum_eq_zero fun d _ => ?_
      have hnc : ¬(j0 + j2 ≤ 2 * d ∧ 2 * d ≤ m + j0 + j2 ∧ m + j0 + j2 ≤ 30) := by
        intro h; exact hnm (Finset.mem_range.mpr (by omega))
      simp only [F]; simp only [hnc, ↓reduceIte]
  rw [hLHS, hRHS]
  trans (∑ d ∈ Finset.range 16, ∑ m ∈ Finset.range 31, ∑ j0 ∈ Finset.range 31, ∑ j2 ∈ Finset.range 31, F d j0 j2 m)
  · refine Finset.sum_congr rfl fun d _ => ?_
    trans (∑ j0 ∈ Finset.range 31, ∑ m ∈ Finset.range 31, ∑ j2 ∈ Finset.range 31, F d j0 j2 m)
    · refine Finset.sum_congr rfl fun j0 _ => Finset.sum_comm
    · exact Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    trans (∑ j0 ∈ Finset.range 31, ∑ d ∈ Finset.range 16, ∑ j2 ∈ Finset.range 31, F d j0 j2 m)
    · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun j0 _ => Finset.sum_comm

/-! ### Stage 3: `M1[m] → M2[m]` (`rem = 30 - m`, expand `(X + 3*l3)^j0`) -/

def sumM2 (rem : Nat) (M1s : List (List SNat)) (p s3 : Nat) : SNat :=
  let hi := Nat.min rem (Nat.add p s3)
  let cnt := Nat.add (Nat.sub hi p) 1
  snatLoop (fun j0 =>
    let j2 := Nat.sub (Nat.add p s3) j0
    let w := Nat.mul (choose30 j0 p) (pow3Tbl31.getD s3 0)
    snatScaleN w (getTri M1s j0 j2)) cnt p (.p 0)

def checkM1toM2 (rem : Nat) (M1s M2s : List (List SNat)) : Bool :=
  (List.range (Nat.add rem 1)).all fun p =>
    (List.range (Nat.add (Nat.sub rem p) 1)).all fun s3 =>
      snatEqC2 (sumM2 rem M1s p s3) (getTri M2s p s3)

theorem stage3_M2_sound (rem : Nat) (hrem : rem ≤ 30) (M1s M2s : List (List SNat))
    (hok : checkM1toM2 rem M1s M2s = true) (X l3 W : ℝ) :
    ∑ j0 ∈ Finset.range (rem + 1), ∑ j2 ∈ Finset.range (rem + 1 - j0),
      (getTri M1s j0 j2).toReal * (X + 3 * l3) ^ j0 * (3 * l3) ^ j2 * W ^ (rem - j0 - j2) =
    ∑ p ∈ Finset.range (rem + 1), ∑ s3 ∈ Finset.range (rem + 1 - p),
      (getTri M2s p s3).toReal * X ^ p * l3 ^ s3 * W ^ (rem - p - s3) := by
  let F : Nat → Nat → Nat → ℝ := fun j0 p s3 =>
    if p ≤ j0 ∧ j0 ≤ p + s3 ∧ p + s3 ≤ rem then
      (getTri M1s j0 (p + s3 - j0)).toReal * ((Nat.choose j0 p : Nat) : ℝ) * (3 : ℝ) ^ s3 *
        X ^ p * l3 ^ s3 * W ^ (rem - p - s3)
    else 0
  have hLHS :
      (∑ j0 ∈ Finset.range (rem + 1), ∑ j2 ∈ Finset.range (rem + 1 - j0),
        (getTri M1s j0 j2).toReal * (X + 3 * l3) ^ j0 * (3 * l3) ^ j2 * W ^ (rem - j0 - j2)) =
      ∑ j0 ∈ Finset.range (rem + 1), ∑ p ∈ Finset.range (rem + 1), ∑ s3 ∈ Finset.range (rem + 1), F j0 p s3 := by
    refine Finset.sum_congr rfl fun j0 hj0 => ?_
    have hj0' : j0 ≤ rem := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj0)
    have hexp : ∀ j2 ∈ Finset.range (rem + 1 - j0),
        (getTri M1s j0 j2).toReal * (X + 3 * l3) ^ j0 * (3 * l3) ^ j2 * W ^ (rem - j0 - j2) =
        ∑ p ∈ Finset.range (j0 + 1),
          (getTri M1s j0 j2).toReal * ((Nat.choose j0 p : Nat) : ℝ) * (3 : ℝ) ^ (j0 - p + j2) *
            X ^ p * l3 ^ (j0 - p + j2) * W ^ (rem - j0 - j2) := by
      intro j2 _
      rw [add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_pow, mul_pow, pow_add, pow_add]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : j0 + 1 ≤ rem + 1))]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p ≤ j0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hsh := sum_range_shift_ind (j0 - p) (rem - j0) (rem + 1) (by omega) (fun s3 =>
        (getTri M1s j0 (p + s3 - j0)).toReal * ((Nat.choose j0 p : Nat) : ℝ) * (3 : ℝ) ^ s3 *
          X ^ p * l3 ^ s3 * W ^ (rem - p - s3))
      have hterm : (∑ j2 ∈ Finset.range (rem + 1 - j0),
          (getTri M1s j0 j2).toReal * ((Nat.choose j0 p : Nat) : ℝ) * (3 : ℝ) ^ (j0 - p + j2) *
            X ^ p * l3 ^ (j0 - p + j2) * W ^ (rem - j0 - j2)) =
          ∑ j2 ∈ Finset.range (rem - j0 + 1),
            (getTri M1s j0 (p + (j0 - p + j2) - j0)).toReal * ((Nat.choose j0 p : Nat) : ℝ) *
              (3 : ℝ) ^ (j0 - p + j2) * X ^ p * l3 ^ (j0 - p + j2) * W ^ (rem - p - (j0 - p + j2)) := by
        rw [show rem + 1 - j0 = rem - j0 + 1 by omega]
        refine Finset.sum_congr rfl fun j2 _ => ?_
        rw [show p + (j0 - p + j2) - j0 = j2 by omega, show rem - p - (j0 - p + j2) = rem - j0 - j2 by omega]
      rw [hterm, hsh]
      refine Finset.sum_congr rfl fun s3 _ => ?_
      simp only [F]
      split_ifs <;> first | rfl | omega
    · intro p _ hnm
      refine Finset.sum_eq_zero fun s3 _ => ?_
      simp only [F]; split_ifs <;> first | rfl | (exfalso; exact hnm (Finset.mem_range.mpr (by omega)))
  have hRHS :
      (∑ p ∈ Finset.range (rem + 1), ∑ s3 ∈ Finset.range (rem + 1 - p),
        (getTri M2s p s3).toReal * X ^ p * l3 ^ s3 * W ^ (rem - p - s3)) =
      ∑ p ∈ Finset.range (rem + 1), ∑ s3 ∈ Finset.range (rem + 1), ∑ j0 ∈ Finset.range (rem + 1), F j0 p s3 := by
    simp only [checkM1toM2, List.all_eq_true, List.mem_range, Nat.add_eq, Nat.sub_eq] at hok
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p ≤ rem := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [← Finset.sum_subset (Finset.range_mono (by omega : rem + 1 - p ≤ rem + 1))]
    · refine Finset.sum_congr rfl fun s3 hs3 => ?_
      have hs3' : p + s3 ≤ rem := by have := Finset.mem_range.mp hs3; omega
      have heq := (snatEqC2_sound _ _ (hok p (by omega) s3 (by omega))).symm
      rw [heq]; unfold sumM2
      rw [snatLoop_toReal, snat_p0_toReal, zero_add, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      have hcnt : Nat.add (Nat.sub (Nat.min rem (Nat.add p s3)) p) 1 = s3 + 1 := by
        simp only [Nat.add_eq, Nat.sub_eq, Nat.min_def]; split_ifs <;> omega
      rw [hcnt]
      have hsh := sum_range_shift_ind p s3 (rem + 1) (by omega) (fun j0 =>
        (getTri M1s j0 (p + s3 - j0)).toReal * ((Nat.choose j0 p : Nat) : ℝ) * (3 : ℝ) ^ s3 *
          X ^ p * l3 ^ s3 * W ^ (rem - p - s3))
      have hterm : (∑ i ∈ Finset.range (s3 + 1),
          (snatScaleN (Nat.mul (choose30 (p + i) p) (pow3Tbl31.getD s3 0))
            (getTri M1s (p + i) (Nat.sub (Nat.add p s3) (p + i)))).toReal * X ^ p * l3 ^ s3 * W ^ (rem - p - s3)) =
          ∑ i ∈ Finset.range (s3 + 1),
            (getTri M1s (p + i) (p + s3 - (p + i))).toReal * ((Nat.choose (p + i) p : Nat) : ℝ) * (3 : ℝ) ^ s3 *
              X ^ p * l3 ^ s3 * W ^ (rem - p - s3) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ s3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [snatScaleN_toReal, Nat.mul_eq, Nat.sub_eq, Nat.add_eq,
            choose30_eq_choose (p + i) p (by omega), pow3Tbl31_getD s3 (by omega)]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      rw [hterm, hsh]
      refine Finset.sum_congr rfl fun j0 _ => ?_
      simp only [F]
      split_ifs <;> first | rfl | omega
    · intro s3 _ hnm
      refine Finset.sum_eq_zero fun j0 _ => ?_
      simp only [F]; split_ifs <;> first | rfl | (exfalso; exact hnm (Finset.mem_range.mpr (by omega)))
  rw [hLHS, hRHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_comm

/-! ### Stage 4: `M2[m] → M3[m]` (`rem = 30 - m`, expand `(U + l3)^(rem - p - s3)`) -/

def sumM3 (rem : Nat) (M2s : List (List SNat)) (p k3 : Nat) : SNat :=
  snatLoop (fun s3 =>
    let w := choose30 (Nat.sub (Nat.sub rem p) s3) (Nat.sub k3 s3)
    snatScaleN w (getTri M2s p s3)) (Nat.add k3 1) 0 (.p 0)

def checkM2toM3 (rem : Nat) (M2s M3s : List (List SNat)) : Bool :=
  (List.range (Nat.add rem 1)).all fun p =>
    (List.range (Nat.add (Nat.sub rem p) 1)).all fun k3 =>
      snatEqC2 (sumM3 rem M2s p k3) (getTri M3s p k3)

theorem stage4_M3_sound (rem : Nat) (hrem : rem ≤ 30) (M2s M3s : List (List SNat))
    (hok : checkM2toM3 rem M2s M3s = true) (X U l3 : ℝ) :
    ∑ p ∈ Finset.range (rem + 1), ∑ s3 ∈ Finset.range (rem + 1 - p),
      (getTri M2s p s3).toReal * X ^ p * l3 ^ s3 * (U + l3) ^ (rem - p - s3) =
    ∑ k3 ∈ Finset.range (rem + 1), l3 ^ k3 *
      ∑ p ∈ Finset.range (rem + 1 - k3),
        (getTri M3s p k3).toReal * X ^ p * U ^ (rem - k3 - p) := by
  simp only [checkM2toM3, List.all_eq_true, List.mem_range, Nat.add_eq, Nat.sub_eq] at hok
  have hinner : ∀ p ∈ Finset.range (rem + 1),
      (∑ s3 ∈ Finset.range (rem + 1 - p), (getTri M2s p s3).toReal * X ^ p * l3 ^ s3 * (U + l3) ^ (rem - p - s3)) =
      ∑ k3 ∈ Finset.range (rem + 1 - p), (getTri M3s p k3).toReal * X ^ p * l3 ^ k3 * U ^ (rem - p - k3) := by
    intro p hp
    have hp' : p ≤ rem := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    let F : Nat → Nat → ℝ := fun s3 k3 =>
      if s3 ≤ k3 then
        (getTri M2s p s3).toReal * ((Nat.choose (rem - p - s3) (k3 - s3) : Nat) : ℝ) *
          X ^ p * l3 ^ k3 * U ^ (rem - p - k3)
      else 0
    have hL : (∑ s3 ∈ Finset.range (rem + 1 - p), (getTri M2s p s3).toReal * X ^ p * l3 ^ s3 * (U + l3) ^ (rem - p - s3)) =
        ∑ s3 ∈ Finset.range (rem + 1 - p), ∑ k3 ∈ Finset.range (rem + 1 - p), F s3 k3 := by
      refine Finset.sum_congr rfl fun s3 hs3 => ?_
      have hs3' : s3 ≤ rem - p := by have := Finset.mem_range.mp hs3; omega
      rw [show U + l3 = l3 + U by ring, add_pow, Finset.mul_sum]
      have hsh := sum_range_shift_ind s3 (rem - p - s3) (rem + 1 - p) (by omega) (fun k3 =>
        (getTri M2s p s3).toReal * ((Nat.choose (rem - p - s3) (k3 - s3) : Nat) : ℝ) *
          X ^ p * l3 ^ k3 * U ^ (rem - p - k3))
      have hterm : (∑ q ∈ Finset.range (rem - p - s3 + 1),
          (getTri M2s p s3).toReal * X ^ p * l3 ^ s3 * (l3 ^ q * U ^ (rem - p - s3 - q) * ↑(Nat.choose (rem - p - s3) q))) =
          ∑ q ∈ Finset.range (rem - p - s3 + 1),
            (getTri M2s p s3).toReal * ((Nat.choose (rem - p - s3) ((s3 + q) - s3) : Nat) : ℝ) *
              X ^ p * l3 ^ (s3 + q) * U ^ (rem - p - (s3 + q)) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Nat.add_sub_cancel_left, pow_add, show rem - p - (s3 + q) = rem - p - s3 - q by omega]; ring
      rw [hterm, hsh]
      refine Finset.sum_congr rfl fun k3 hk3 => ?_
      have hk3' : k3 ≤ rem - p := by have := Finset.mem_range.mp hk3; omega
      simp only [F]
      split_ifs <;> first | rfl | omega
    have hR : (∑ k3 ∈ Finset.range (rem + 1 - p), (getTri M3s p k3).toReal * X ^ p * l3 ^ k3 * U ^ (rem - p - k3)) =
        ∑ k3 ∈ Finset.range (rem + 1 - p), ∑ s3 ∈ Finset.range (rem + 1 - p), F s3 k3 := by
      refine Finset.sum_congr rfl fun k3 hk3 => ?_
      have hk3' : k3 ≤ rem - p := by have := Finset.mem_range.mp hk3; omega
      have heq := (snatEqC2_sound _ _ (hok p (by omega) k3 (by omega))).symm
      rw [heq]; unfold sumM3
      rw [snatLoop_toReal, snat_p0_toReal, zero_add, Nat.add_eq, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : k3 + 1 ≤ rem + 1 - p))]
      · refine Finset.sum_congr rfl fun s3 hs3 => ?_
        have hs3' : s3 ≤ k3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs3)
        rw [Nat.zero_add, snatScaleN_toReal, Nat.sub_eq, Nat.sub_eq, Nat.sub_eq,
            choose30_eq_choose _ _ (by omega)]
        simp only [F]; simp only [hs3', ↓reduceIte]; ring
      · intro s3 _ hnm
        simp only [F]; split_ifs <;> first | rfl | (exfalso; exact hnm (Finset.mem_range.mpr (by omega)))
    rw [hL, hR, Finset.sum_comm]
  rw [Finset.sum_congr rfl hinner]
  rw [sum_tri_comm rem (fun p k3 => (getTri M3s p k3).toReal * X ^ p * l3 ^ k3 * U ^ (rem - p - k3))]
  refine Finset.sum_congr rfl fun k3 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show rem - p - k3 = rem - k3 - p by omega]; ring

/-! ### Stage 5: `M3[m] → M4a[m] → G[m] ≤ -1` (`rem = 30 - m`, expand `(4*U + 2*l0)^p` then `(l0 + l1)^(N - a)`) -/

def sumM4a (N k3 : Nat) (M3s : List (List SNat)) (a : Nat) : SNat :=
  snatLoop (fun p =>
    let w := Nat.mul (choose30 p a) (Nat.mul (pow2Tbl31.getD a 0) (pow4Tbl31.getD (Nat.sub p a) 0))
    snatScaleN w (getTri M3s p k3)) (Nat.add (Nat.sub N a) 1) a (.p 0)

def checkM3toM4a (rem : Nat) (M3s M4as : List (List SNat)) : Bool :=
  (List.range (Nat.add rem 1)).all fun k3 =>
    let N := Nat.sub rem k3
    (List.range (Nat.add N 1)).all fun a =>
      snatEqC2 (sumM4a N k3 M3s a) (getTri M4as k3 a)

def sumG (N k3 i1 : Nat) (M4as : List (List SNat)) : SNat :=
  snatLoop (fun a =>
    let w := choose30 (Nat.sub N a) i1
    snatScaleN w (getTri M4as k3 a)) (Nat.add (Nat.sub N i1) 1) 0 (.p 0)

def checkM4atoGneg (rem : Nat) (M4as : List (List SNat)) : Bool :=
  (List.range (Nat.add rem 1)).all fun k3 =>
    let N := Nat.sub rem k3
    (List.range (Nat.add N 1)).all fun i1 =>
      isNegSNat (sumG N k3 i1 M4as)

theorem stage5_G_neg_slice (rem : Nat) (hrem : rem ≤ 30) (M3s M4as : List (List SNat))
    (h34 : checkM3toM4a rem M3s M4as = true) (h4G : checkM4atoGneg rem M4as = true)
    {l0 l1 l3 : ℝ} (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl3 : 0 ≤ l3) :
    (∑ k3 ∈ Finset.range (rem + 1), l3 ^ k3 *
      ∑ p ∈ Finset.range (rem + 1 - k3),
        (getTri M3s p k3).toReal * (6 * l0 + 4 * l1) ^ p * (l0 + l1) ^ (rem - k3 - p)) ≤
    -(∑ k3 ∈ Finset.range (rem + 1), l3 ^ k3 *
      ∑ i1 ∈ Finset.range (rem + 1 - k3), l1 ^ i1 * l0 ^ (rem - k3 - i1)) := by
  simp only [checkM3toM4a, List.all_eq_true, List.mem_range, Nat.add_eq, Nat.sub_eq] at h34
  simp only [checkM4atoGneg, List.all_eq_true, List.mem_range, Nat.add_eq, Nat.sub_eq] at h4G
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k3 hk3 => ?_
  have hk3' : k3 ≤ rem := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk3)
  set N := rem - k3
  have hN : N ≤ 30 := by omega
  rw [show rem + 1 - k3 = N + 1 by omega]
  have hstep5a :
      (∑ p ∈ Finset.range (N + 1), (getTri M3s p k3).toReal * (6 * l0 + 4 * l1) ^ p * (l0 + l1) ^ (N - p)) =
      ∑ a ∈ Finset.range (N + 1), (getTri M4as k3 a).toReal * l0 ^ a * (l0 + l1) ^ (N - a) := by
    let F : Nat → Nat → ℝ := fun p a =>
      if a ≤ p then
        (getTri M3s p k3).toReal * ((Nat.choose p a : Nat) : ℝ) * (2 : ℝ) ^ a * (4 : ℝ) ^ (p - a) *
          l0 ^ a * (l0 + l1) ^ (N - a)
      else 0
    have hL : (∑ p ∈ Finset.range (N + 1), (getTri M3s p k3).toReal * (6 * l0 + 4 * l1) ^ p * (l0 + l1) ^ (N - p)) =
        ∑ p ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (N + 1), F p a := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rw [show 6 * l0 + 4 * l1 = 2 * l0 + 4 * (l0 + l1) by ring, add_pow, Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : p + 1 ≤ N + 1))]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have ha' : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        simp only [F]; simp only [ha', ↓reduceIte]
        rw [mul_pow, mul_pow, show (l0 + l1) ^ (N - a) = (l0 + l1) ^ (p - a) * (l0 + l1) ^ (N - p) by
          rw [← pow_add]; congr 1; omega]
        ring
      · intro a _ hnm
        simp only [F]; split_ifs <;> first | rfl | (exfalso; exact hnm (Finset.mem_range.mpr (by omega)))
    have hR : (∑ a ∈ Finset.range (N + 1), (getTri M4as k3 a).toReal * l0 ^ a * (l0 + l1) ^ (N - a)) =
        ∑ a ∈ Finset.range (N + 1), ∑ p ∈ Finset.range (N + 1), F p a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have heq := (snatEqC2_sound _ _ (h34 k3 (by omega) a (by omega))).symm
      rw [heq]; unfold sumM4a
      rw [snatLoop_toReal, snat_p0_toReal, zero_add, Nat.add_eq, Nat.sub_eq, Finset.sum_mul, Finset.sum_mul]
      have hsh := sum_range_shift_ind a (N - a) (N + 1) (by omega) (fun p =>
        (getTri M3s p k3).toReal * ((Nat.choose p a : Nat) : ℝ) * (2 : ℝ) ^ a * (4 : ℝ) ^ (p - a) *
          l0 ^ a * (l0 + l1) ^ (N - a))
      have hterm : (∑ i ∈ Finset.range (N - a + 1),
          (snatScaleN (Nat.mul (choose30 (a + i) a) (Nat.mul (pow2Tbl31.getD a 0) (pow4Tbl31.getD (Nat.sub (a + i) a) 0)))
            (getTri M3s (a + i) k3)).toReal * l0 ^ a * (l0 + l1) ^ (N - a)) =
          ∑ i ∈ Finset.range (N - a + 1),
            (getTri M3s (a + i) k3).toReal * ((Nat.choose (a + i) a : Nat) : ℝ) * (2 : ℝ) ^ a * (4 : ℝ) ^ (a + i - a) *
              l0 ^ a * (l0 + l1) ^ (N - a) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ N - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [snatScaleN_toReal, Nat.mul_eq, Nat.mul_eq, Nat.sub_eq,
            choose30_eq_choose (a + i) a (by omega), pow2Tbl31_getD a (by omega), pow4Tbl31_getD (a + i - a) (by omega)]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      rw [hterm, hsh]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      simp only [F]
      split_ifs <;> first | rfl | omega
    rw [hL, hR, Finset.sum_comm]
  have hstep5b :
      (∑ a ∈ Finset.range (N + 1), (getTri M4as k3 a).toReal * l0 ^ a * (l0 + l1) ^ (N - a)) =
      ∑ i1 ∈ Finset.range (N + 1), (sumG N k3 i1 M4as).toReal * l1 ^ i1 * l0 ^ (N - i1) := by
    let F : Nat → Nat → ℝ := fun a i1 =>
      if a + i1 ≤ N then
        (getTri M4as k3 a).toReal * ((Nat.choose (N - a) i1 : Nat) : ℝ) * l1 ^ i1 * l0 ^ (N - i1)
      else 0
    have hL : (∑ a ∈ Finset.range (N + 1), (getTri M4as k3 a).toReal * l0 ^ a * (l0 + l1) ^ (N - a)) =
        ∑ a ∈ Finset.range (N + 1), ∑ i1 ∈ Finset.range (N + 1), F a i1 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [show l0 + l1 = l1 + l0 by ring, add_pow, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : N - a + 1 ≤ N + 1))]
      · refine Finset.sum_congr rfl fun i1 hi1 => ?_
        have hi1' : a + i1 ≤ N := by have := Finset.mem_range.mp hi1; omega
        simp only [F]; simp only [hi1', ↓reduceIte]
        rw [show l0 ^ (N - i1) = l0 ^ a * l0 ^ (N - a - i1) by rw [← pow_add]; congr 1; omega]
        ring
      · intro i1 _ hnm
        simp only [F]; split_ifs <;> first | rfl | (exfalso; exact hnm (Finset.mem_range.mpr (by omega)))
    have hR : (∑ i1 ∈ Finset.range (N + 1), (sumG N k3 i1 M4as).toReal * l1 ^ i1 * l0 ^ (N - i1)) =
        ∑ i1 ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (N + 1), F a i1 := by
      refine Finset.sum_congr rfl fun i1 hi1 => ?_
      have hi1' : i1 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1)
      unfold sumG
      rw [snatLoop_toReal, snat_p0_toReal, zero_add, Nat.add_eq, Nat.sub_eq, Finset.sum_mul, Finset.sum_mul]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : N - i1 + 1 ≤ N + 1))]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have ha' : a + i1 ≤ N := by have := Finset.mem_range.mp ha; omega
        rw [Nat.zero_add, snatScaleN_toReal, Nat.sub_eq, choose30_eq_choose (N - a) i1 (by omega)]
        simp only [F]; simp only [ha', ↓reduceIte]; ring
      · intro a _ hnm
        simp only [F]; split_ifs <;> first | rfl | (exfalso; exact hnm (Finset.mem_range.mpr (by omega)))
    rw [hL, hR, Finset.sum_comm]
  rw [hstep5a, hstep5b]
  have hl3_nn : 0 ≤ l3 ^ k3 := pow_nonneg hl3 k3
  have hneg_rw : -(l3 ^ k3 * ∑ i1 ∈ Finset.range (N + 1), l1 ^ i1 * l0 ^ (N - i1)) =
      l3 ^ k3 * ∑ i1 ∈ Finset.range (N + 1), (-1 : ℝ) * l1 ^ i1 * l0 ^ (N - i1) := by
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i1 _ => by ring
  rw [hneg_rw]
  refine mul_le_mul_of_nonneg_left ?_ hl3_nn
  refine Finset.sum_le_sum fun i1 hi1 => ?_
  have hi1' : i1 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1)
  have hneg : (sumG N k3 i1 M4as).toReal ≤ -1 := isNegSNat_sound _ (h4G k3 (by omega) i1 (by omega))
  have hmon_nn : 0 ≤ l1 ^ i1 * l0 ^ (N - i1) := mul_nonneg (pow_nonneg hl1 i1) (pow_nonneg hl0 (N - i1))
  nlinarith

/-! ### Master Chart 2 Negativity Theorem (Zero Splits!) -/

private lemma sum_pow30_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + b + c + d = 1) : 0 < (a ^ 30 + b ^ 30 + d ^ 30) + c ^ 30 := by
  have hp0 : 0 ≤ a ^ 30 := pow_nonneg ha 30
  have hp1 : 0 ≤ b ^ 30 := pow_nonneg hb 30
  have hp2 : 0 ≤ c ^ 30 := pow_nonneg hc 30
  have hp3 : 0 ≤ d ^ 30 := pow_nonneg hd 30
  by_cases h0 : 0 < a
  · have := pow_pos h0 30; linarith
  · by_cases h1 : 0 < b
    · have := pow_pos h1 30; linarith
    · by_cases h2 : 0 < c
      · have := pow_pos h2 30; linarith
      · have h3 : 0 < d := by linarith
        have := pow_pos h3 30; linarith

theorem chart2_neg_of_simplex_cert
    (H : List (List (List SNat))) (hHlen : H.length = 16)
    (hH : ∀ d ∈ Finset.range 16, checkHSlice d (H.getD d []) = true)
    (M1 M2 M3 M4a : Nat → List (List SNat))
    (hM1 : ∀ m ∈ Finset.range 31, checkM1Slice H m (M1 m) = true)
    (hM2 : ∀ m ∈ Finset.range 31, checkM1toM2 (30 - m) (M1 m) (M2 m) = true)
    (hM3 : ∀ m ∈ Finset.range 31, checkM2toM3 (30 - m) (M2 m) (M3 m) = true)
    (hM4 : ∀ m ∈ Finset.range 31, checkM3toM4a (30 - m) (M3 m) (M4a m) = true)
    (hG  : ∀ m ∈ Finset.range 31, checkM4atoGneg (30 - m) (M4a m) = true)
    {y0 y1 y2 : ℝ} (_hy2 : 0 ≤ y2) (hy12 : y2 ≤ y1) (hy01 : y1 ≤ y0)
    (hbelow : y0 ≤ (21 : ℝ) / 10) (hsum : (21 : ℝ) / 5 ≤ y0 + y1 + y2) :
    P_monom_scaled y0 y1 y2 < 0 := by
  set l0 : ℝ := (10 * (y0 + y1 + y2) - 42) / 21
  set l1 : ℝ := (21 - 10 * y0) / 7
  set l2 : ℝ := 10 * (y1 - y2) / 21
  set l3 : ℝ := 20 * (y0 - y1) / 21
  have hl0 : 0 ≤ l0 := by simp only [l0]; linarith
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hl3 : 0 ≤ l3 := by simp only [l3]; linarith
  have hlsum : l0 + l1 + l2 + l3 = 1 := by simp only [l0, l1, l2, l3]; ring
  set U : ℝ := l0 + l1
  set W : ℝ := U + l3
  set X : ℝ := 6 * l0 + 4 * l1
  set A : ℝ := X + 3 * l3
  set B : ℝ := 6 * l2
  set C : ℝ := 3 * l3
  have hWl2 : W + l2 = 1 := by simp only [W, U]; linarith
  have hy0_eq : 20 * y0 = 7 * (A + B + C) := by simp only [A, B, C, X, l0, l1, l2, l3]; ring
  have hy1_eq : 20 * y1 = 7 * (A + B) := by simp only [A, B, X, l0, l1, l2, l3]; ring
  have hy2_eq : 20 * y2 = 7 * A := by simp only [A, X, l0, l1, l3]; ring
  have h20P : (20 : ℝ) ^ 30 * P_monom_scaled y0 y1 y2 =
      (flatMonoms.map fun (c, a, b, k) =>
        c.toReal * (7 : ℝ) ^ (2 * (a + b + k)) * (20 : ℝ) ^ (30 - 2 * (a + b + k)) *
          ((A + B + C) ^ (2 * a) * (A + B) ^ (2 * b) * A ^ (2 * k))).sum := by
    rw [← flatMonoms_eval_eq y0 y1 y2]
    have hmul_sum : ∀ (l : List (SNat × Nat × Nat × Nat)),
        (∀ t ∈ l, t.2.1 + t.2.2.1 + t.2.2.2 ≤ 15) →
        (20 : ℝ) ^ 30 * (l.map fun (c, a, b, k) => c.toReal * (y0 ^ 2) ^ a * (y1 ^ 2) ^ b * (y2 ^ 2) ^ k).sum =
        (l.map fun (c, a, b, k) =>
          c.toReal * (7 : ℝ) ^ (2 * (a + b + k)) * (20 : ℝ) ^ (30 - 2 * (a + b + k)) *
            ((A + B + C) ^ (2 * a) * (A + B) ^ (2 * b) * A ^ (2 * k))).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons t rest ih =>
        rcases t with ⟨c, a, b, k⟩
        have habk : a + b + k ≤ 15 := hl (c, a, b, k) List.mem_cons_self
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add,
            ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))]
        congr 1; dsimp only
        have h20_split : (20 : ℝ) ^ 30 = (20 : ℝ) ^ (30 - 2 * (a + b + k)) *
            ((20 : ℝ) ^ (2 * a) * (20 : ℝ) ^ (2 * b) * (20 : ℝ) ^ (2 * k)) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have h7_split : (7 : ℝ) ^ (2 * (a + b + k)) =
            (7 : ℝ) ^ (2 * a) * (7 : ℝ) ^ (2 * b) * (7 : ℝ) ^ (2 * k) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [h20_split, h7_split, ← pow_mul, ← pow_mul, ← pow_mul]
        calc (20 : ℝ) ^ (30 - 2 * (a + b + k)) * ((20 : ℝ) ^ (2 * a) * (20 : ℝ) ^ (2 * b) * (20 : ℝ) ^ (2 * k)) *
              (c.toReal * y0 ^ (2 * a) * y1 ^ (2 * b) * y2 ^ (2 * k))
            = c.toReal * (20 : ℝ) ^ (30 - 2 * (a + b + k)) *
                ((20 * y0) ^ (2 * a) * (20 * y1) ^ (2 * b) * (20 * y2) ^ (2 * k)) := by
              rw [mul_pow, mul_pow, mul_pow]; ring
          _ = c.toReal * (20 : ℝ) ^ (30 - 2 * (a + b + k)) *
                ((7 * (A + B + C)) ^ (2 * a) * (7 * (A + B)) ^ (2 * b) * (7 * A) ^ (2 * k)) := by
              rw [hy0_eq, hy1_eq, hy2_eq]
          _ = c.toReal * ((7 : ℝ) ^ (2 * a) * (7 : ℝ) ^ (2 * b) * (7 : ℝ) ^ (2 * k)) *
                (20 : ℝ) ^ (30 - 2 * (a + b + k)) *
                ((A + B + C) ^ (2 * a) * (A + B) ^ (2 * b) * A ^ (2 * k)) := by
              rw [mul_pow, mul_pow, mul_pow]; ring
    exact hmul_sum flatMonoms flatMonoms_deg15
  set Sall : ℝ := ∑ m ∈ Finset.range 31, l2 ^ m *
      ∑ k3 ∈ Finset.range (30 - m + 1), l3 ^ k3 *
        ∑ i1 ∈ Finset.range (30 - m + 1 - k3), l1 ^ i1 * l0 ^ (30 - m - k3 - i1)
  have hchain : (20 : ℝ) ^ 30 * P_monom_scaled y0 y1 y2 ≤ -Sall := by
    rw [h20P, ← stage1_H_sound H hH A B C W l2 hWl2]
    rw [stage2_M1_sound H hHlen M1 hM1 A C W l2]
    simp only [Sall]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm' : m ≤ 30 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hrem : 30 - m ≤ 30 := by omega
    rw [show 31 - m = (30 - m) + 1 by omega]
    rw [stage3_M2_sound (30 - m) hrem (M1 m) (M2 m) (hM2 m hm) X l3 W]
    rw [stage4_M3_sound (30 - m) hrem (M2 m) (M3 m) (hM3 m hm) X U l3]
    have h5 := stage5_G_neg_slice (30 - m) hrem (M3 m) (M4a m) (hM4 m hm) (hG m hm) hl0 hl1 hl3
    have hl2_nn : 0 ≤ l2 ^ m := pow_nonneg hl2 m
    nlinarith
  have hpos_sum : (0 : ℝ) < Sall := by
    let termM : Nat → ℝ := fun m => l2 ^ m *
        ∑ k3 ∈ Finset.range (30 - m + 1), l3 ^ k3 *
          ∑ i1 ∈ Finset.range (30 - m + 1 - k3), l1 ^ i1 * l0 ^ (30 - m - k3 - i1)
    have hterm_nn : ∀ m ∈ Finset.range 31, 0 ≤ termM m := fun m _ =>
      mul_nonneg (pow_nonneg hl2 m) (Finset.sum_nonneg fun k3 _ =>
        mul_nonneg (pow_nonneg hl3 k3) (Finset.sum_nonneg fun i1 _ =>
          mul_nonneg (pow_nonneg hl1 i1) (pow_nonneg hl0 _)))
    have h_pair : termM 0 + termM 30 ≤ Sall := by
      have hsub : ({0, 30} : Finset Nat) ⊆ Finset.range 31 := by decide
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := termM) hsub (fun m hm _ => hterm_nn m hm)
      rw [Finset.sum_pair (by decide : (0 : Nat) ≠ 30)] at hle
      exact hle
    have h_m30_eq : termM 30 = l2 ^ 30 := by simp [termM]
    have h_m0_ge : l0 ^ 30 + l1 ^ 30 + l3 ^ 30 ≤ termM 0 := by
      let termK : Nat → ℝ := fun k3 => l3 ^ k3 * ∑ i1 ∈ Finset.range (31 - k3), l1 ^ i1 * l0 ^ (30 - k3 - i1)
      have hm0_eq : termM 0 = ∑ k3 ∈ Finset.range 31, termK k3 := by
        simp only [termM, termK, pow_zero, one_mul, Nat.sub_zero]
      have hk_nn : ∀ k3 ∈ Finset.range 31, 0 ≤ termK k3 := fun k3 _ =>
        mul_nonneg (pow_nonneg hl3 k3) (Finset.sum_nonneg fun i1 _ =>
          mul_nonneg (pow_nonneg hl1 i1) (pow_nonneg hl0 _))
      have h030 : termK 0 + termK 30 ≤ termM 0 := by
        rw [hm0_eq]
        have hsub : ({0, 30} : Finset Nat) ⊆ Finset.range 31 := by decide
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := termK) hsub (fun k3 hk3 _ => hk_nn k3 hk3)
        rw [Finset.sum_pair (by decide : (0 : Nat) ≠ 30)] at hle
        exact hle
      have hk30 : termK 30 = l3 ^ 30 := by simp [termK]
      have hk0_ge : l0 ^ 30 + l1 ^ 30 ≤ termK 0 := by
        let termI : Nat → ℝ := fun i1 => l1 ^ i1 * l0 ^ (30 - i1)
        have htk0 : termK 0 = ∑ i1 ∈ Finset.range 31, termI i1 := by
          simp only [termK, termI, pow_zero, one_mul, Nat.sub_zero]
        rw [htk0]
        have hsub : ({0, 30} : Finset Nat) ⊆ Finset.range 31 := by decide
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := termI) hsub (fun i1 _ _ =>
          mul_nonneg (pow_nonneg hl1 i1) (pow_nonneg hl0 _))
        rw [Finset.sum_pair (by decide : (0 : Nat) ≠ 30)] at hle
        simpa [termI] using hle
      exact le_trans (add_le_add hk0_ge (le_of_eq hk30.symm)) h030
    have h_one_pos : 0 < (l0 ^ 30 + l1 ^ 30 + l3 ^ 30) + l2 ^ 30 := sum_pow30_pos hl0 hl1 hl2 hl3 hlsum
    exact lt_of_lt_of_le h_one_pos (le_trans (add_le_add h_m0_ge (le_of_eq h_m30_eq.symm)) h_pair)
  have h20_pos : (0 : ℝ) < (20 : ℝ) ^ 30 := by positivity
  have hprod_neg : (20 : ℝ) ^ 30 * P_monom_scaled y0 y1 y2 < 0 :=
    lt_of_le_of_lt hchain (neg_lt_zero.mpr hpos_sum)
  exact (mul_neg_iff.mp hprod_neg).resolve_right (fun h => not_lt.mpr h20_pos.le h.1) |>.2

end Tet
