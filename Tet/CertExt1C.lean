module

public import Tet.BernsteinTree
public import Tet.CertExt1Grids

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_5 : checkGridWF 15 c1_g5 = true := rfl

def c1_t5 : BernTree := (.rot (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)))) .leafNeg)))))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_5 : checkBernTreeFast 15 BIAS1 c1_t5 c1_g5 = true := rfl
theorem c1_neg_5 : GridNeg 15 BIAS1 c1_g5 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t5 c1_g5 (checkGridWF_sound 15 c1_g5 c1_wf_5) c1_ok_5

theorem c1_wf_7 : checkGridWF 15 c1_g7 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_7 : angSplitGridFast c1_g7 = (c1_g5, c1_g6) := rfl

theorem c1_wf_17 : checkGridWF 15 c1_g17 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_17 : radSplitGridNat c1_g17 = (c1_g15, c1_g16) := rfl

theorem c1_wf_22 : checkGridWF 15 c1_g22 = true := rfl

theorem c1_r1_22 : rotGridNat 15 c1_g22 = c1_g22_r1 := rfl
theorem c1_r2_22 : rotGridNat 15 c1_g22_r1 = c1_g22_r2 := rfl
theorem c1_wf_22_r2 : checkGridWF 15 c1_g22_r2 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_22 : angSplitGridFast c1_g22_r2 = (c1_g12, c1_g21) := rfl

theorem c1_wf_25 : checkGridWF 15 c1_g25 = true := rfl

def c1_t25 : BernTree := (.splitRad .leafNeg (.splitE0 (.splitRad .leafNeg (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg)) .leafNeg))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_25 : checkBernTreeFast 15 BIAS1 c1_t25 c1_g25 = true := rfl
theorem c1_neg_25 : GridNeg 15 BIAS1 c1_g25 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t25 c1_g25 (checkGridWF_sound 15 c1_g25 c1_wf_25) c1_ok_25

theorem c1_wf_29 : checkGridWF 15 c1_g29 = true := rfl

theorem c1_r1_29 : rotGridNat 15 c1_g29 = c1_g29_r1 := rfl
theorem c1_r2_29 : rotGridNat 15 c1_g29_r1 = c1_g29_r2 := rfl
theorem c1_wf_29_r2 : checkGridWF 15 c1_g29_r2 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_29 : angSplitGridFast c1_g29_r2 = (c1_g23, c1_g28) := rfl

theorem c1_wf_31 : checkGridWF 15 c1_g31 = true := rfl

def c1_t31 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_31 : checkBernTreeFast 15 BIAS1 c1_t31 c1_g31 = true := rfl
theorem c1_neg_31 : GridNeg 15 BIAS1 c1_g31 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t31 c1_g31 (checkGridWF_sound 15 c1_g31 c1_wf_31) c1_ok_31

theorem c1_wf_34 : checkGridWF 15 c1_g34 = true := rfl

def c1_t34 : BernTree := (.splitE0 (.rot (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg)
set_option maxHeartbeats 1000000 in
private theorem c1_ok_34 : checkBernTreeFast 15 BIAS1 c1_t34 c1_g34 = true := rfl
theorem c1_neg_34 : GridNeg 15 BIAS1 c1_g34 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t34 c1_g34 (checkGridWF_sound 15 c1_g34 c1_wf_34) c1_ok_34

theorem c1_wf_37 : checkGridWF 15 c1_g37 = true := rfl

theorem c1_r1_37 : rotGridNat 15 c1_g37 = c1_g37_r1 := rfl
theorem c1_r2_37 : rotGridNat 15 c1_g37_r1 = c1_g37_r2 := rfl
theorem c1_wf_37_r2 : checkGridWF 15 c1_g37_r2 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_37 : angSplitGridFast c1_g37_r2 = (c1_g35, c1_g36) := rfl

theorem c1_wf_44 : checkGridWF 15 c1_g44 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_44 : radSplitGridNat c1_g44 = (c1_g42, c1_g43) := rfl

theorem c1_wf_52 : checkGridWF 15 c1_g52 = true := rfl

def c1_t52 : BernTree := (.rot (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_52 : checkBernTreeFast 15 BIAS1 c1_t52 c1_g52 = true := rfl
theorem c1_neg_52 : GridNeg 15 BIAS1 c1_g52 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t52 c1_g52 (checkGridWF_sound 15 c1_g52 c1_wf_52) c1_ok_52

theorem c1_wf_53 : checkGridWF 15 c1_g53 = true := rfl

theorem c1_r1_53 : rotGridNat 15 c1_g53 = c1_g53_r1 := rfl
theorem c1_wf_53_r1 : checkGridWF 15 c1_g53_r1 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_53 : angSplitGridFast c1_g53_r1 = (c1_g51, c1_g52) := rfl

theorem c1_wf_55 : checkGridWF 15 c1_g55 = true := rfl

def c1_t55 : BernTree := (.splitE0 (.rot (.splitE0 .leafNeg (.splitRad (.rot (.splitE0 .leafNeg .leafNeg)) (.rot (.splitE0 .leafNeg .leafNeg))))) .leafNeg)
set_option maxHeartbeats 1000000 in
private theorem c1_ok_55 : checkBernTreeFast 15 BIAS1 c1_t55 c1_g55 = true := rfl
theorem c1_neg_55 : GridNeg 15 BIAS1 c1_g55 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t55 c1_g55 (checkGridWF_sound 15 c1_g55 c1_wf_55) c1_ok_55

theorem c1_wf_56 : checkGridWF 15 c1_g56 = true := rfl

def c1_t56 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_56 : checkBernTreeFast 15 BIAS1 c1_t56 c1_g56 = true := rfl
theorem c1_neg_56 : GridNeg 15 BIAS1 c1_g56 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t56 c1_g56 (checkGridWF_sound 15 c1_g56 c1_wf_56) c1_ok_56

theorem c1_wf_61 : checkGridWF 15 c1_g61 = true := rfl

def c1_t61 : BernTree := (.splitRad .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg))) .leafNeg)))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_61 : checkBernTreeFast 15 BIAS1 c1_t61 c1_g61 = true := rfl
theorem c1_neg_61 : GridNeg 15 BIAS1 c1_g61 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t61 c1_g61 (checkGridWF_sound 15 c1_g61 c1_wf_61) c1_ok_61

theorem c1_wf_62 : checkGridWF 15 c1_g62 = true := rfl

theorem c1_r1_62 : rotGridNat 15 c1_g62 = c1_g62_r1 := rfl
theorem c1_r2_62 : rotGridNat 15 c1_g62_r1 = c1_g62_r2 := rfl
theorem c1_wf_62_r2 : checkGridWF 15 c1_g62_r2 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_62 : angSplitGridFast c1_g62_r2 = (c1_g60, c1_g61) := rfl

theorem c1_wf_66 : checkGridWF 15 c1_g66 = true := rfl

theorem c1_r1_66 : rotGridNat 15 c1_g66 = c1_g66_r1 := rfl
theorem c1_r2_66 : rotGridNat 15 c1_g66_r1 = c1_g66_r2 := rfl
theorem c1_wf_66_r2 : checkGridWF 15 c1_g66_r2 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_66 : angSplitGridFast c1_g66_r2 = (c1_g54, c1_g65) := rfl

theorem c1_wf_70 : checkGridWF 15 c1_g70 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_70 : angSplitGridFast c1_g70 = (c1_g48, c1_g69) := rfl

theorem c1_wf_73 : checkGridWF 15 c1_g73 = true := rfl

def c1_t73 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_73 : checkBernTreeFast 15 BIAS1 c1_t73 c1_g73 = true := rfl
theorem c1_neg_73 : GridNeg 15 BIAS1 c1_g73 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t73 c1_g73 (checkGridWF_sound 15 c1_g73 c1_wf_73) c1_ok_73

theorem c1_wf_79 : checkGridWF 15 c1_g79 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_79 : angSplitGridFast c1_g79 = (c1_g73, c1_g78) := rfl

theorem c1_wf_85 : checkGridWF 15 c1_g85 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_85 : radSplitGridNat c1_g85 = (c1_g83, c1_g84) := rfl

theorem c1_wf_86 : checkGridWF 15 c1_g86 = true := rfl

def c1_t86 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_86 : checkBernTreeFast 15 BIAS1 c1_t86 c1_g86 = true := rfl
theorem c1_neg_86 : GridNeg 15 BIAS1 c1_g86 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t86 c1_g86 (checkGridWF_sound 15 c1_g86 c1_wf_86) c1_ok_86

theorem c1_wf_90 : checkGridWF 15 c1_g90 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_90 : radSplitGridNat c1_g90 = (c1_g30, c1_g89) := rfl


end Tet
