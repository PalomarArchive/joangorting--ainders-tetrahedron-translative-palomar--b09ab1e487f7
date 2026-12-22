/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Tet.Chart2Core
public import Tet.CertExt2H
public import Tet.CertExt2A
public import Tet.CertExt2B
public import Tet.CertExt2C
public import Tet.CertExt2D

/-!
# Tet.CertExt2

Chart 2 exact zero-split 3D-simplex negativity certificate (`0 ≤ y2 ≤ y1 ≤ y0 < 21/10`,
`21/5 ≤ y0 + y1 + y2`):
- Verifies all `5,456` degree-30 exact integer simplex coefficients of `20^30 * P_monom_scaled`
  are strictly negative (`≤ -1`) across 5 pure 1D-binomial passes (`H → M1 → M2 → M3 → M4a → G`).
- Zero splits, zero rounding, zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Tet

noncomputable def c2_M1 : Nat → List (List SNat)
  | 0 => c2_M1_0
  | 1 => c2_M1_1
  | 2 => c2_M1_2
  | 3 => c2_M1_3
  | 4 => c2_M1_4
  | 5 => c2_M1_5
  | 6 => c2_M1_6
  | 7 => c2_M1_7
  | 8 => c2_M1_8
  | 9 => c2_M1_9
  | 10 => c2_M1_10
  | 11 => c2_M1_11
  | 12 => c2_M1_12
  | 13 => c2_M1_13
  | 14 => c2_M1_14
  | 15 => c2_M1_15
  | 16 => c2_M1_16
  | 17 => c2_M1_17
  | 18 => c2_M1_18
  | 19 => c2_M1_19
  | 20 => c2_M1_20
  | 21 => c2_M1_21
  | 22 => c2_M1_22
  | 23 => c2_M1_23
  | 24 => c2_M1_24
  | 25 => c2_M1_25
  | 26 => c2_M1_26
  | 27 => c2_M1_27
  | 28 => c2_M1_28
  | 29 => c2_M1_29
  | 30 => c2_M1_30
  | _ => []

noncomputable def c2_M2 : Nat → List (List SNat)
  | 0 => c2_M2_0
  | 1 => c2_M2_1
  | 2 => c2_M2_2
  | 3 => c2_M2_3
  | 4 => c2_M2_4
  | 5 => c2_M2_5
  | 6 => c2_M2_6
  | 7 => c2_M2_7
  | 8 => c2_M2_8
  | 9 => c2_M2_9
  | 10 => c2_M2_10
  | 11 => c2_M2_11
  | 12 => c2_M2_12
  | 13 => c2_M2_13
  | 14 => c2_M2_14
  | 15 => c2_M2_15
  | 16 => c2_M2_16
  | 17 => c2_M2_17
  | 18 => c2_M2_18
  | 19 => c2_M2_19
  | 20 => c2_M2_20
  | 21 => c2_M2_21
  | 22 => c2_M2_22
  | 23 => c2_M2_23
  | 24 => c2_M2_24
  | 25 => c2_M2_25
  | 26 => c2_M2_26
  | 27 => c2_M2_27
  | 28 => c2_M2_28
  | 29 => c2_M2_29
  | 30 => c2_M2_30
  | _ => []

noncomputable def c2_M3 : Nat → List (List SNat)
  | 0 => c2_M3_0
  | 1 => c2_M3_1
  | 2 => c2_M3_2
  | 3 => c2_M3_3
  | 4 => c2_M3_4
  | 5 => c2_M3_5
  | 6 => c2_M3_6
  | 7 => c2_M3_7
  | 8 => c2_M3_8
  | 9 => c2_M3_9
  | 10 => c2_M3_10
  | 11 => c2_M3_11
  | 12 => c2_M3_12
  | 13 => c2_M3_13
  | 14 => c2_M3_14
  | 15 => c2_M3_15
  | 16 => c2_M3_16
  | 17 => c2_M3_17
  | 18 => c2_M3_18
  | 19 => c2_M3_19
  | 20 => c2_M3_20
  | 21 => c2_M3_21
  | 22 => c2_M3_22
  | 23 => c2_M3_23
  | 24 => c2_M3_24
  | 25 => c2_M3_25
  | 26 => c2_M3_26
  | 27 => c2_M3_27
  | 28 => c2_M3_28
  | 29 => c2_M3_29
  | 30 => c2_M3_30
  | _ => []

noncomputable def c2_M4a : Nat → List (List SNat)
  | 0 => c2_M4a_0
  | 1 => c2_M4a_1
  | 2 => c2_M4a_2
  | 3 => c2_M4a_3
  | 4 => c2_M4a_4
  | 5 => c2_M4a_5
  | 6 => c2_M4a_6
  | 7 => c2_M4a_7
  | 8 => c2_M4a_8
  | 9 => c2_M4a_9
  | 10 => c2_M4a_10
  | 11 => c2_M4a_11
  | 12 => c2_M4a_12
  | 13 => c2_M4a_13
  | 14 => c2_M4a_14
  | 15 => c2_M4a_15
  | 16 => c2_M4a_16
  | 17 => c2_M4a_17
  | 18 => c2_M4a_18
  | 19 => c2_M4a_19
  | 20 => c2_M4a_20
  | 21 => c2_M4a_21
  | 22 => c2_M4a_22
  | 23 => c2_M4a_23
  | 24 => c2_M4a_24
  | 25 => c2_M4a_25
  | 26 => c2_M4a_26
  | 27 => c2_M4a_27
  | 28 => c2_M4a_28
  | 29 => c2_M4a_29
  | 30 => c2_M4a_30
  | _ => []


private theorem c2_hH : ∀ d ∈ Finset.range 16, checkHSlice d (c2_H.getD d []) = true := by
  intro d hd
  have hd' : d < 16 := Finset.mem_range.mp hd
  match d with
  | 0 => simpa [c2_H] using c2_chkH_0
  | 1 => simpa [c2_H] using c2_chkH_1
  | 2 => simpa [c2_H] using c2_chkH_2
  | 3 => simpa [c2_H] using c2_chkH_3
  | 4 => simpa [c2_H] using c2_chkH_4
  | 5 => simpa [c2_H] using c2_chkH_5
  | 6 => simpa [c2_H] using c2_chkH_6
  | 7 => simpa [c2_H] using c2_chkH_7
  | 8 => simpa [c2_H] using c2_chkH_8
  | 9 => simpa [c2_H] using c2_chkH_9
  | 10 => simpa [c2_H] using c2_chkH_10
  | 11 => simpa [c2_H] using c2_chkH_11
  | 12 => simpa [c2_H] using c2_chkH_12
  | 13 => simpa [c2_H] using c2_chkH_13
  | 14 => simpa [c2_H] using c2_chkH_14
  | 15 => simpa [c2_H] using c2_chkH_15
  | d + 16 => omega

private theorem c2_hM1 : ∀ i ∈ Finset.range 31, checkM1Slice c2_H i (c2_M1 i) = true := by
  intro i hi
  have hi' : i < 31 := Finset.mem_range.mp hi
  match i with
  | 0 => exact c2_chkM1_0
  | 1 => exact c2_chkM1_1
  | 2 => exact c2_chkM1_2
  | 3 => exact c2_chkM1_3
  | 4 => exact c2_chkM1_4
  | 5 => exact c2_chkM1_5
  | 6 => exact c2_chkM1_6
  | 7 => exact c2_chkM1_7
  | 8 => exact c2_chkM1_8
  | 9 => exact c2_chkM1_9
  | 10 => exact c2_chkM1_10
  | 11 => exact c2_chkM1_11
  | 12 => exact c2_chkM1_12
  | 13 => exact c2_chkM1_13
  | 14 => exact c2_chkM1_14
  | 15 => exact c2_chkM1_15
  | 16 => exact c2_chkM1_16
  | 17 => exact c2_chkM1_17
  | 18 => exact c2_chkM1_18
  | 19 => exact c2_chkM1_19
  | 20 => exact c2_chkM1_20
  | 21 => exact c2_chkM1_21
  | 22 => exact c2_chkM1_22
  | 23 => exact c2_chkM1_23
  | 24 => exact c2_chkM1_24
  | 25 => exact c2_chkM1_25
  | 26 => exact c2_chkM1_26
  | 27 => exact c2_chkM1_27
  | 28 => exact c2_chkM1_28
  | 29 => exact c2_chkM1_29
  | 30 => exact c2_chkM1_30
  | i + 31 => omega

private theorem c2_hM2 : ∀ i ∈ Finset.range 31, checkM1toM2 (30 - i) (c2_M1 i) (c2_M2 i) = true := by
  intro i hi
  have hi' : i < 31 := Finset.mem_range.mp hi
  match i with
  | 0 => exact c2_chkM2_0
  | 1 => exact c2_chkM2_1
  | 2 => exact c2_chkM2_2
  | 3 => exact c2_chkM2_3
  | 4 => exact c2_chkM2_4
  | 5 => exact c2_chkM2_5
  | 6 => exact c2_chkM2_6
  | 7 => exact c2_chkM2_7
  | 8 => exact c2_chkM2_8
  | 9 => exact c2_chkM2_9
  | 10 => exact c2_chkM2_10
  | 11 => exact c2_chkM2_11
  | 12 => exact c2_chkM2_12
  | 13 => exact c2_chkM2_13
  | 14 => exact c2_chkM2_14
  | 15 => exact c2_chkM2_15
  | 16 => exact c2_chkM2_16
  | 17 => exact c2_chkM2_17
  | 18 => exact c2_chkM2_18
  | 19 => exact c2_chkM2_19
  | 20 => exact c2_chkM2_20
  | 21 => exact c2_chkM2_21
  | 22 => exact c2_chkM2_22
  | 23 => exact c2_chkM2_23
  | 24 => exact c2_chkM2_24
  | 25 => exact c2_chkM2_25
  | 26 => exact c2_chkM2_26
  | 27 => exact c2_chkM2_27
  | 28 => exact c2_chkM2_28
  | 29 => exact c2_chkM2_29
  | 30 => exact c2_chkM2_30
  | i + 31 => omega

private theorem c2_hM3 : ∀ i ∈ Finset.range 31, checkM2toM3 (30 - i) (c2_M2 i) (c2_M3 i) = true := by
  intro i hi
  have hi' : i < 31 := Finset.mem_range.mp hi
  match i with
  | 0 => exact c2_chkM3_0
  | 1 => exact c2_chkM3_1
  | 2 => exact c2_chkM3_2
  | 3 => exact c2_chkM3_3
  | 4 => exact c2_chkM3_4
  | 5 => exact c2_chkM3_5
  | 6 => exact c2_chkM3_6
  | 7 => exact c2_chkM3_7
  | 8 => exact c2_chkM3_8
  | 9 => exact c2_chkM3_9
  | 10 => exact c2_chkM3_10
  | 11 => exact c2_chkM3_11
  | 12 => exact c2_chkM3_12
  | 13 => exact c2_chkM3_13
  | 14 => exact c2_chkM3_14
  | 15 => exact c2_chkM3_15
  | 16 => exact c2_chkM3_16
  | 17 => exact c2_chkM3_17
  | 18 => exact c2_chkM3_18
  | 19 => exact c2_chkM3_19
  | 20 => exact c2_chkM3_20
  | 21 => exact c2_chkM3_21
  | 22 => exact c2_chkM3_22
  | 23 => exact c2_chkM3_23
  | 24 => exact c2_chkM3_24
  | 25 => exact c2_chkM3_25
  | 26 => exact c2_chkM3_26
  | 27 => exact c2_chkM3_27
  | 28 => exact c2_chkM3_28
  | 29 => exact c2_chkM3_29
  | 30 => exact c2_chkM3_30
  | i + 31 => omega

private theorem c2_hM4 : ∀ i ∈ Finset.range 31, checkM3toM4a (30 - i) (c2_M3 i) (c2_M4a i) = true := by
  intro i hi
  have hi' : i < 31 := Finset.mem_range.mp hi
  match i with
  | 0 => exact c2_chkM4_0
  | 1 => exact c2_chkM4_1
  | 2 => exact c2_chkM4_2
  | 3 => exact c2_chkM4_3
  | 4 => exact c2_chkM4_4
  | 5 => exact c2_chkM4_5
  | 6 => exact c2_chkM4_6
  | 7 => exact c2_chkM4_7
  | 8 => exact c2_chkM4_8
  | 9 => exact c2_chkM4_9
  | 10 => exact c2_chkM4_10
  | 11 => exact c2_chkM4_11
  | 12 => exact c2_chkM4_12
  | 13 => exact c2_chkM4_13
  | 14 => exact c2_chkM4_14
  | 15 => exact c2_chkM4_15
  | 16 => exact c2_chkM4_16
  | 17 => exact c2_chkM4_17
  | 18 => exact c2_chkM4_18
  | 19 => exact c2_chkM4_19
  | 20 => exact c2_chkM4_20
  | 21 => exact c2_chkM4_21
  | 22 => exact c2_chkM4_22
  | 23 => exact c2_chkM4_23
  | 24 => exact c2_chkM4_24
  | 25 => exact c2_chkM4_25
  | 26 => exact c2_chkM4_26
  | 27 => exact c2_chkM4_27
  | 28 => exact c2_chkM4_28
  | 29 => exact c2_chkM4_29
  | 30 => exact c2_chkM4_30
  | i + 31 => omega

private theorem c2_hG : ∀ i ∈ Finset.range 31, checkM4atoGneg (30 - i) (c2_M4a i) = true := by
  intro i hi
  have hi' : i < 31 := Finset.mem_range.mp hi
  match i with
  | 0 => exact c2_chkG_0
  | 1 => exact c2_chkG_1
  | 2 => exact c2_chkG_2
  | 3 => exact c2_chkG_3
  | 4 => exact c2_chkG_4
  | 5 => exact c2_chkG_5
  | 6 => exact c2_chkG_6
  | 7 => exact c2_chkG_7
  | 8 => exact c2_chkG_8
  | 9 => exact c2_chkG_9
  | 10 => exact c2_chkG_10
  | 11 => exact c2_chkG_11
  | 12 => exact c2_chkG_12
  | 13 => exact c2_chkG_13
  | 14 => exact c2_chkG_14
  | 15 => exact c2_chkG_15
  | 16 => exact c2_chkG_16
  | 17 => exact c2_chkG_17
  | 18 => exact c2_chkG_18
  | 19 => exact c2_chkG_19
  | 20 => exact c2_chkG_20
  | 21 => exact c2_chkG_21
  | 22 => exact c2_chkG_22
  | 23 => exact c2_chkG_23
  | 24 => exact c2_chkG_24
  | 25 => exact c2_chkG_25
  | 26 => exact c2_chkG_26
  | 27 => exact c2_chkG_27
  | 28 => exact c2_chkG_28
  | 29 => exact c2_chkG_29
  | 30 => exact c2_chkG_30
  | i + 31 => omega


/-- Chart 2 exact negativity theorem:
    `0 ≤ y2 ≤ y1 ≤ y0 < 21/10` and `21/5 ≤ y0 + y1 + y2` implies `P_monom_scaled y0 y1 y2 < 0`! -/
theorem chart2_neg {y0 y1 y2 : ℝ} (hy2 : 0 ≤ y2) (hy12 : y2 ≤ y1) (hy01 : y1 ≤ y0)
    (hbelow : y0 < (21 : ℝ) / 10) (hsum : (21 : ℝ) / 5 ≤ y0 + y1 + y2) :
    P_monom_scaled y0 y1 y2 < 0 :=
  chart2_neg_of_simplex_cert c2_H rfl c2_hH c2_M1 c2_M2 c2_M3 c2_M4a
    c2_hM1 c2_hM2 c2_hM3 c2_hM4 c2_hG hy2 hy12 hy01 (le_of_lt hbelow) hsum

end Tet
