module

public import Tet.BernsteinTree
public import Tet.CertExt1Grids

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_3 : checkGridWF 15 c1_g3 = true := rfl

def c1_t3 : BernTree := (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitE0 .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg)))))) .leafNeg))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_3 : checkBernTreeFast 15 BIAS1 c1_t3 c1_g3 = true := rfl
theorem c1_neg_3 : GridNeg 15 BIAS1 c1_g3 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t3 c1_g3 (checkGridWF_sound 15 c1_g3 c1_wf_3) c1_ok_3

theorem c1_wf_6 : checkGridWF 15 c1_g6 = true := rfl

def c1_t6 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 1000000 in
private theorem c1_ok_6 : checkBernTreeFast 15 BIAS1 c1_t6 c1_g6 = true := rfl
theorem c1_neg_6 : GridNeg 15 BIAS1 c1_g6 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t6 c1_g6 (checkGridWF_sound 15 c1_g6 c1_wf_6) c1_ok_6

theorem c1_wf_13 : checkGridWF 15 c1_g13 = true := rfl

def c1_t13 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 1000000 in
private theorem c1_ok_13 : checkBernTreeFast 15 BIAS1 c1_t13 c1_g13 = true := rfl
theorem c1_neg_13 : GridNeg 15 BIAS1 c1_g13 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t13 c1_g13 (checkGridWF_sound 15 c1_g13 c1_wf_13) c1_ok_13

theorem c1_wf_19 : checkGridWF 15 c1_g19 = true := rfl

def c1_t19 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_19 : checkBernTreeFast 15 BIAS1 c1_t19 c1_g19 = true := rfl
theorem c1_neg_19 : GridNeg 15 BIAS1 c1_g19 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t19 c1_g19 (checkGridWF_sound 15 c1_g19 c1_wf_19) c1_ok_19

theorem c1_wf_21 : checkGridWF 15 c1_g21 = true := rfl

theorem c1_r1_21 : rotGridNat 15 c1_g21 = c1_g21_r1 := rfl
theorem c1_wf_21_r1 : checkGridWF 15 c1_g21_r1 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_21 : angSplitGridFast c1_g21_r1 = (c1_g13, c1_g20) := rfl

theorem c1_wf_24 : checkGridWF 15 c1_g24 = true := rfl

def c1_t24 : BernTree := (.rot (.splitE0 .leafNeg (.splitE0 .leafNeg (.splitRad (.splitRad (.splitE0 .leafNeg .leafNeg) .leafNeg) .leafNeg))))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_24 : checkBernTreeFast 15 BIAS1 c1_t24 c1_g24 = true := rfl
theorem c1_neg_24 : GridNeg 15 BIAS1 c1_g24 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t24 c1_g24 (checkGridWF_sound 15 c1_g24 c1_wf_24) c1_ok_24

theorem c1_wf_26 : checkGridWF 15 c1_g26 = true := rfl

def c1_t26 : BernTree := (.rot (.splitE0 .leafNeg (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_26 : checkBernTreeFast 15 BIAS1 c1_t26 c1_g26 = true := rfl
theorem c1_neg_26 : GridNeg 15 BIAS1 c1_g26 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t26 c1_g26 (checkGridWF_sound 15 c1_g26 c1_wf_26) c1_ok_26

theorem c1_wf_28 : checkGridWF 15 c1_g28 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_28 : radSplitGridNat c1_g28 = (c1_g24, c1_g27) := rfl

theorem c1_wf_35 : checkGridWF 15 c1_g35 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_35 : radSplitGridNat c1_g35 = (c1_g33, c1_g34) := rfl

theorem c1_wf_36 : checkGridWF 15 c1_g36 = true := rfl

def c1_t36 : BernTree := (.splitRad (.rot (.splitE0 .leafNeg .leafNeg)) .leafNeg)
set_option maxHeartbeats 1000000 in
private theorem c1_ok_36 : checkBernTreeFast 15 BIAS1 c1_t36 c1_g36 = true := rfl
theorem c1_neg_36 : GridNeg 15 BIAS1 c1_g36 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t36 c1_g36 (checkGridWF_sound 15 c1_g36 c1_wf_36) c1_ok_36

theorem c1_wf_40 : checkGridWF 15 c1_g40 = true := rfl

def c1_t40 : BernTree := (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)))) (.splitRad .leafNeg .leafNeg))))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_40 : checkBernTreeFast 15 BIAS1 c1_t40 c1_g40 = true := rfl
theorem c1_neg_40 : GridNeg 15 BIAS1 c1_g40 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t40 c1_g40 (checkGridWF_sound 15 c1_g40 c1_wf_40) c1_ok_40

theorem c1_wf_43 : checkGridWF 15 c1_g43 = true := rfl

def c1_t43 : BernTree := (.rot (.rot (.splitE0 .leafNeg .leafNeg)))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_43 : checkBernTreeFast 15 BIAS1 c1_t43 c1_g43 = true := rfl
theorem c1_neg_43 : GridNeg 15 BIAS1 c1_g43 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t43 c1_g43 (checkGridWF_sound 15 c1_g43 c1_wf_43) c1_ok_43

theorem c1_wf_49 : checkGridWF 15 c1_g49 = true := rfl

def c1_t49 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_49 : checkBernTreeFast 15 BIAS1 c1_t49 c1_g49 = true := rfl
theorem c1_neg_49 : GridNeg 15 BIAS1 c1_g49 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t49 c1_g49 (checkGridWF_sound 15 c1_g49 c1_wf_49) c1_ok_49

theorem c1_wf_50 : checkGridWF 15 c1_g50 = true := rfl

def c1_t50 : BernTree := (.splitE0 .leafNeg (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) (.splitRad .leafNeg (.splitE0 .leafNeg .leafNeg)))))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_50 : checkBernTreeFast 15 BIAS1 c1_t50 c1_g50 = true := rfl
theorem c1_neg_50 : GridNeg 15 BIAS1 c1_g50 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t50 c1_g50 (checkGridWF_sound 15 c1_g50 c1_wf_50) c1_ok_50

theorem c1_wf_51 : checkGridWF 15 c1_g51 = true := rfl

theorem c1_r1_51 : rotGridNat 15 c1_g51 = c1_g51_r1 := rfl
theorem c1_r2_51 : rotGridNat 15 c1_g51_r1 = c1_g51_r2 := rfl
theorem c1_wf_51_r2 : checkGridWF 15 c1_g51_r2 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_51 : angSplitGridFast c1_g51_r2 = (c1_g49, c1_g50) := rfl

theorem c1_wf_59 : checkGridWF 15 c1_g59 = true := rfl

theorem c1_r1_59 : rotGridNat 15 c1_g59 = c1_g59_r1 := rfl
theorem c1_r2_59 : rotGridNat 15 c1_g59_r1 = c1_g59_r2 := rfl
theorem c1_wf_59_r2 : checkGridWF 15 c1_g59_r2 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_59 : angSplitGridFast c1_g59_r2 = (c1_g57, c1_g58) := rfl

theorem c1_wf_65 : checkGridWF 15 c1_g65 = true := rfl

theorem c1_r1_65 : rotGridNat 15 c1_g65 = c1_g65_r1 := rfl
theorem c1_wf_65_r1 : checkGridWF 15 c1_g65_r1 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_65 : angSplitGridFast c1_g65_r1 = (c1_g63, c1_g64) := rfl

theorem c1_wf_69 : checkGridWF 15 c1_g69 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_69 : radSplitGridNat c1_g69 = (c1_g53, c1_g68) := rfl

theorem c1_wf_72 : checkGridWF 15 c1_g72 = true := rfl

def c1_t72 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_72 : checkBernTreeFast 15 BIAS1 c1_t72 c1_g72 = true := rfl
theorem c1_neg_72 : GridNeg 15 BIAS1 c1_g72 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t72 c1_g72 (checkGridWF_sound 15 c1_g72 c1_wf_72) c1_ok_72

theorem c1_wf_78 : checkGridWF 15 c1_g78 = true := rfl

theorem c1_r1_78 : rotGridNat 15 c1_g78 = c1_g78_r1 := rfl
theorem c1_wf_78_r1 : checkGridWF 15 c1_g78_r1 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_78 : angSplitGridFast c1_g78_r1 = (c1_g76, c1_g77) := rfl

theorem c1_wf_83 : checkGridWF 15 c1_g83 = true := rfl

theorem c1_r1_83 : rotGridNat 15 c1_g83 = c1_g83_r1 := rfl
theorem c1_r2_83 : rotGridNat 15 c1_g83_r1 = c1_g83_r2 := rfl
theorem c1_wf_83_r2 : checkGridWF 15 c1_g83_r2 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_83 : angSplitGridFast c1_g83_r2 = (c1_g71, c1_g82) := rfl

theorem c1_wf_84 : checkGridWF 15 c1_g84 = true := rfl

def c1_t84 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_84 : checkBernTreeFast 15 BIAS1 c1_t84 c1_g84 = true := rfl
theorem c1_neg_84 : GridNeg 15 BIAS1 c1_g84 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t84 c1_g84 (checkGridWF_sound 15 c1_g84 c1_wf_84) c1_ok_84

theorem c1_wf_89 : checkGridWF 15 c1_g89 = true := rfl

theorem c1_r1_89 : rotGridNat 15 c1_g89 = c1_g89_r1 := rfl
theorem c1_r2_89 : rotGridNat 15 c1_g89_r1 = c1_g89_r2 := rfl
theorem c1_wf_89_r2 : checkGridWF 15 c1_g89_r2 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_89 : angSplitGridFast c1_g89_r2 = (c1_g39, c1_g88) := rfl


end Tet
