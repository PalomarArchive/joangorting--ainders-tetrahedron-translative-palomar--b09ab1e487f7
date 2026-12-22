module

public import Tet.BernsteinTree
public import Tet.CertExt1Grids

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_0 : checkGridWF 15 c1_g0 = true := rfl

def c1_t0 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_0 : checkBernTreeFast 15 BIAS1 c1_t0 c1_g0 = true := rfl
theorem c1_neg_0 : GridNeg 15 BIAS1 c1_g0 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t0 c1_g0 (checkGridWF_sound 15 c1_g0 c1_wf_0) c1_ok_0

theorem c1_wf_9 : checkGridWF 15 c1_g9 = true := rfl

def c1_t9 : BernTree := (.rot (.splitE0 (.splitE0 .leafNeg (.splitRad .leafNeg .leafNeg)) (.splitE0 (.splitE0 .leafNeg .leafNeg) .leafNeg)))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_9 : checkBernTreeFast 15 BIAS1 c1_t9 c1_g9 = true := rfl
theorem c1_neg_9 : GridNeg 15 BIAS1 c1_g9 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t9 c1_g9 (checkGridWF_sound 15 c1_g9 c1_wf_9) c1_ok_9

theorem c1_wf_10 : checkGridWF 15 c1_g10 = true := rfl

theorem c1_r1_10 : rotGridNat 15 c1_g10 = c1_g10_r1 := rfl
theorem c1_r2_10 : rotGridNat 15 c1_g10_r1 = c1_g10_r2 := rfl
theorem c1_wf_10_r2 : checkGridWF 15 c1_g10_r2 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_10 : angSplitGridFast c1_g10_r2 = (c1_g8, c1_g9) := rfl

theorem c1_wf_14 : checkGridWF 15 c1_g14 = true := rfl

def c1_t14 : BernTree := (.splitRad (.splitRad (.splitE0 .leafNeg .leafNeg) .leafNeg) .leafNeg)
set_option maxHeartbeats 1000000 in
private theorem c1_ok_14 : checkBernTreeFast 15 BIAS1 c1_t14 c1_g14 = true := rfl
theorem c1_neg_14 : GridNeg 15 BIAS1 c1_g14 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t14 c1_g14 (checkGridWF_sound 15 c1_g14 c1_wf_14) c1_ok_14

theorem c1_wf_15 : checkGridWF 15 c1_g15 = true := rfl

def c1_t15 : BernTree := (.splitRad .leafNeg (.splitE0 (.splitE0 .leafNeg .leafNeg) .leafNeg))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_15 : checkBernTreeFast 15 BIAS1 c1_t15 c1_g15 = true := rfl
theorem c1_neg_15 : GridNeg 15 BIAS1 c1_g15 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t15 c1_g15 (checkGridWF_sound 15 c1_g15 c1_wf_15) c1_ok_15

theorem c1_wf_18 : checkGridWF 15 c1_g18 = true := rfl

theorem c1_r1_18 : rotGridNat 15 c1_g18 = c1_g18_r1 := rfl
theorem c1_r2_18 : rotGridNat 15 c1_g18_r1 = c1_g18_r2 := rfl
theorem c1_wf_18_r2 : checkGridWF 15 c1_g18_r2 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_18 : angSplitGridFast c1_g18_r2 = (c1_g14, c1_g17) := rfl

theorem c1_wf_23 : checkGridWF 15 c1_g23 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_23 : radSplitGridNat c1_g23 = (c1_g11, c1_g22) := rfl

theorem c1_wf_30 : checkGridWF 15 c1_g30 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_30 : radSplitGridNat c1_g30 = (c1_g4, c1_g29) := rfl

theorem c1_wf_32 : checkGridWF 15 c1_g32 = true := rfl

def c1_t32 : BernTree := (.rot (.splitE0 (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg))))) .leafNeg) .leafNeg))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_32 : checkBernTreeFast 15 BIAS1 c1_t32 c1_g32 = true := rfl
theorem c1_neg_32 : GridNeg 15 BIAS1 c1_g32 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t32 c1_g32 (checkGridWF_sound 15 c1_g32 c1_wf_32) c1_ok_32

theorem c1_wf_38 : checkGridWF 15 c1_g38 = true := rfl

def c1_t38 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_38 : checkBernTreeFast 15 BIAS1 c1_t38 c1_g38 = true := rfl
theorem c1_neg_38 : GridNeg 15 BIAS1 c1_g38 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t38 c1_g38 (checkGridWF_sound 15 c1_g38 c1_wf_38) c1_ok_38

theorem c1_wf_39 : checkGridWF 15 c1_g39 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_39 : radSplitGridNat c1_g39 = (c1_g37, c1_g38) := rfl

theorem c1_wf_47 : checkGridWF 15 c1_g47 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_47 : radSplitGridNat c1_g47 = (c1_g45, c1_g46) := rfl

theorem c1_wf_54 : checkGridWF 15 c1_g54 = true := rfl

def c1_t54 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 1000000 in
private theorem c1_ok_54 : checkBernTreeFast 15 BIAS1 c1_t54 c1_g54 = true := rfl
theorem c1_neg_54 : GridNeg 15 BIAS1 c1_g54 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t54 c1_g54 (checkGridWF_sound 15 c1_g54 c1_wf_54) c1_ok_54

theorem c1_wf_58 : checkGridWF 15 c1_g58 = true := rfl

def c1_t58 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_58 : checkBernTreeFast 15 BIAS1 c1_t58 c1_g58 = true := rfl
theorem c1_neg_58 : GridNeg 15 BIAS1 c1_g58 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t58 c1_g58 (checkGridWF_sound 15 c1_g58 c1_wf_58) c1_ok_58

theorem c1_wf_60 : checkGridWF 15 c1_g60 = true := rfl

def c1_t60 : BernTree := (.splitRad (.splitE0 .leafNeg .leafNeg) .leafNeg)
set_option maxHeartbeats 1000000 in
private theorem c1_ok_60 : checkBernTreeFast 15 BIAS1 c1_t60 c1_g60 = true := rfl
theorem c1_neg_60 : GridNeg 15 BIAS1 c1_g60 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t60 c1_g60 (checkGridWF_sound 15 c1_g60 c1_wf_60) c1_ok_60

theorem c1_wf_63 : checkGridWF 15 c1_g63 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_63 : radSplitGridNat c1_g63 = (c1_g59, c1_g62) := rfl

theorem c1_wf_67 : checkGridWF 15 c1_g67 = true := rfl

def c1_t67 : BernTree := (.rot (.splitE0 .leafNeg .leafNeg))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_67 : checkBernTreeFast 15 BIAS1 c1_t67 c1_g67 = true := rfl
theorem c1_neg_67 : GridNeg 15 BIAS1 c1_g67 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t67 c1_g67 (checkGridWF_sound 15 c1_g67 c1_wf_67) c1_ok_67

theorem c1_wf_74 : checkGridWF 15 c1_g74 = true := rfl

def c1_t74 : BernTree := (.splitRad (.rot (.rot (.splitE0 .leafNeg (.splitRad (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg)) .leafNeg)))) .leafNeg)
set_option maxHeartbeats 1000000 in
private theorem c1_ok_74 : checkBernTreeFast 15 BIAS1 c1_t74 c1_g74 = true := rfl
theorem c1_neg_74 : GridNeg 15 BIAS1 c1_g74 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t74 c1_g74 (checkGridWF_sound 15 c1_g74 c1_wf_74) c1_ok_74

theorem c1_wf_75 : checkGridWF 15 c1_g75 = true := rfl

def c1_t75 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_75 : checkBernTreeFast 15 BIAS1 c1_t75 c1_g75 = true := rfl
theorem c1_neg_75 : GridNeg 15 BIAS1 c1_g75 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t75 c1_g75 (checkGridWF_sound 15 c1_g75 c1_wf_75) c1_ok_75

theorem c1_wf_76 : checkGridWF 15 c1_g76 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_76 : angSplitGridFast c1_g76 = (c1_g74, c1_g75) := rfl

theorem c1_wf_80 : checkGridWF 15 c1_g80 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_80 : angSplitGridFast c1_g80 = (c1_g72, c1_g79) := rfl

theorem c1_wf_87 : checkGridWF 15 c1_g87 = true := rfl

theorem c1_r1_87 : rotGridNat 15 c1_g87 = c1_g87_r1 := rfl
theorem c1_wf_87_r1 : checkGridWF 15 c1_g87_r1 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_87 : angSplitGridFast c1_g87_r1 = (c1_g85, c1_g86) := rfl


end Tet
