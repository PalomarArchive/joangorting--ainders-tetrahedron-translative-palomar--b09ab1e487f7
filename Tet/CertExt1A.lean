module

public import Tet.BernsteinTree
public import Tet.CertExt1Grids

@[expose] public section

namespace Tet

set_option maxRecDepth 4096

theorem c1_wf_1 : checkGridWF 15 c1_g1 = true := rfl

def c1_t1 : BernTree := (.splitE0 (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg (.rot (.splitE0 (.rot (.rot (.splitE0 .leafNeg .leafNeg))) .leafNeg)))))) .leafNeg)
set_option maxHeartbeats 1000000 in
private theorem c1_ok_1 : checkBernTreeFast 15 BIAS1 c1_t1 c1_g1 = true := rfl
theorem c1_neg_1 : GridNeg 15 BIAS1 c1_g1 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t1 c1_g1 (checkGridWF_sound 15 c1_g1 c1_wf_1) c1_ok_1

theorem c1_wf_2 : checkGridWF 15 c1_g2 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_2 : radSplitGridNat c1_g2 = (c1_g0, c1_g1) := rfl

theorem c1_wf_4 : checkGridWF 15 c1_g4 = true := rfl

theorem c1_r1_4 : rotGridNat 15 c1_g4 = c1_g4_r1 := rfl
theorem c1_r2_4 : rotGridNat 15 c1_g4_r1 = c1_g4_r2 := rfl
theorem c1_wf_4_r2 : checkGridWF 15 c1_g4_r2 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_4 : angSplitGridFast c1_g4_r2 = (c1_g2, c1_g3) := rfl

theorem c1_wf_8 : checkGridWF 15 c1_g8 = true := rfl

def c1_t8 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_8 : checkBernTreeFast 15 BIAS1 c1_t8 c1_g8 = true := rfl
theorem c1_neg_8 : GridNeg 15 BIAS1 c1_g8 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t8 c1_g8 (checkGridWF_sound 15 c1_g8 c1_wf_8) c1_ok_8

theorem c1_wf_11 : checkGridWF 15 c1_g11 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_11 : radSplitGridNat c1_g11 = (c1_g7, c1_g10) := rfl

theorem c1_wf_12 : checkGridWF 15 c1_g12 = true := rfl

def c1_t12 : BernTree := (.rot (.splitE0 .leafNeg (.splitRad .leafNeg (.splitRad (.splitE0 .leafNeg .leafNeg) .leafNeg))))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_12 : checkBernTreeFast 15 BIAS1 c1_t12 c1_g12 = true := rfl
theorem c1_neg_12 : GridNeg 15 BIAS1 c1_g12 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t12 c1_g12 (checkGridWF_sound 15 c1_g12 c1_wf_12) c1_ok_12

theorem c1_wf_16 : checkGridWF 15 c1_g16 = true := rfl

def c1_t16 : BernTree := (.splitE0 .leafNeg (.splitRad (.rot (.splitE0 (.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg .leafNeg)))) .leafNeg)) .leafNeg))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_16 : checkBernTreeFast 15 BIAS1 c1_t16 c1_g16 = true := rfl
theorem c1_neg_16 : GridNeg 15 BIAS1 c1_g16 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t16 c1_g16 (checkGridWF_sound 15 c1_g16 c1_wf_16) c1_ok_16

theorem c1_wf_20 : checkGridWF 15 c1_g20 = true := rfl

theorem c1_r1_20 : rotGridNat 15 c1_g20 = c1_g20_r1 := rfl
theorem c1_wf_20_r1 : checkGridWF 15 c1_g20_r1 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_20 : angSplitGridFast c1_g20_r1 = (c1_g18, c1_g19) := rfl

theorem c1_wf_27 : checkGridWF 15 c1_g27 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_27 : angSplitGridFast c1_g27 = (c1_g25, c1_g26) := rfl

theorem c1_wf_33 : checkGridWF 15 c1_g33 = true := rfl

theorem c1_r1_33 : rotGridNat 15 c1_g33 = c1_g33_r1 := rfl
theorem c1_r2_33 : rotGridNat 15 c1_g33_r1 = c1_g33_r2 := rfl
theorem c1_wf_33_r2 : checkGridWF 15 c1_g33_r2 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_33 : angSplitGridFast c1_g33_r2 = (c1_g31, c1_g32) := rfl

theorem c1_wf_41 : checkGridWF 15 c1_g41 = true := rfl

def c1_t41 : BernTree := (.rot (.splitE0 .leafNeg (.rot (.splitE0 (.splitRad .leafNeg .leafNeg) .leafNeg))))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_41 : checkBernTreeFast 15 BIAS1 c1_t41 c1_g41 = true := rfl
theorem c1_neg_41 : GridNeg 15 BIAS1 c1_g41 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t41 c1_g41 (checkGridWF_sound 15 c1_g41 c1_wf_41) c1_ok_41

theorem c1_wf_42 : checkGridWF 15 c1_g42 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_42 : angSplitGridFast c1_g42 = (c1_g40, c1_g41) := rfl

theorem c1_wf_45 : checkGridWF 15 c1_g45 = true := rfl

def c1_t45 : BernTree := (.rot (.rot (.splitE0 (.rot (.rot (.splitE0 (.splitRad (.splitE0 .leafNeg .leafNeg) .leafNeg) (.splitRad .leafNeg .leafNeg)))) .leafNeg)))
set_option maxHeartbeats 1000000 in
private theorem c1_ok_45 : checkBernTreeFast 15 BIAS1 c1_t45 c1_g45 = true := rfl
theorem c1_neg_45 : GridNeg 15 BIAS1 c1_g45 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t45 c1_g45 (checkGridWF_sound 15 c1_g45 c1_wf_45) c1_ok_45

theorem c1_wf_46 : checkGridWF 15 c1_g46 = true := rfl

def c1_t46 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_46 : checkBernTreeFast 15 BIAS1 c1_t46 c1_g46 = true := rfl
theorem c1_neg_46 : GridNeg 15 BIAS1 c1_g46 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t46 c1_g46 (checkGridWF_sound 15 c1_g46 c1_wf_46) c1_ok_46

theorem c1_wf_48 : checkGridWF 15 c1_g48 = true := rfl

theorem c1_r1_48 : rotGridNat 15 c1_g48 = c1_g48_r1 := rfl
theorem c1_r2_48 : rotGridNat 15 c1_g48_r1 = c1_g48_r2 := rfl
theorem c1_wf_48_r2 : checkGridWF 15 c1_g48_r2 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_48 : angSplitGridFast c1_g48_r2 = (c1_g44, c1_g47) := rfl

theorem c1_wf_57 : checkGridWF 15 c1_g57 = true := rfl

theorem c1_r1_57 : rotGridNat 15 c1_g57 = c1_g57_r1 := rfl
theorem c1_wf_57_r1 : checkGridWF 15 c1_g57_r1 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_57 : angSplitGridFast c1_g57_r1 = (c1_g55, c1_g56) := rfl

theorem c1_wf_64 : checkGridWF 15 c1_g64 = true := rfl

def c1_t64 : BernTree := (.splitRad .leafNeg .leafNeg)
set_option maxHeartbeats 1000000 in
private theorem c1_ok_64 : checkBernTreeFast 15 BIAS1 c1_t64 c1_g64 = true := rfl
theorem c1_neg_64 : GridNeg 15 BIAS1 c1_g64 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t64 c1_g64 (checkGridWF_sound 15 c1_g64 c1_wf_64) c1_ok_64

theorem c1_wf_68 : checkGridWF 15 c1_g68 = true := rfl

theorem c1_r1_68 : rotGridNat 15 c1_g68 = c1_g68_r1 := rfl
theorem c1_wf_68_r1 : checkGridWF 15 c1_g68_r1 = true := rfl
set_option maxHeartbeats 1000000 in
theorem c1_sp_68 : angSplitGridFast c1_g68_r1 = (c1_g66, c1_g67) := rfl

theorem c1_wf_71 : checkGridWF 15 c1_g71 = true := rfl

def c1_t71 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_71 : checkBernTreeFast 15 BIAS1 c1_t71 c1_g71 = true := rfl
theorem c1_neg_71 : GridNeg 15 BIAS1 c1_g71 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t71 c1_g71 (checkGridWF_sound 15 c1_g71 c1_wf_71) c1_ok_71

theorem c1_wf_77 : checkGridWF 15 c1_g77 = true := rfl

def c1_t77 : BernTree := (.splitE0 .leafNeg .leafNeg)
set_option maxHeartbeats 1000000 in
private theorem c1_ok_77 : checkBernTreeFast 15 BIAS1 c1_t77 c1_g77 = true := rfl
theorem c1_neg_77 : GridNeg 15 BIAS1 c1_g77 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t77 c1_g77 (checkGridWF_sound 15 c1_g77 c1_wf_77) c1_ok_77

theorem c1_wf_81 : checkGridWF 15 c1_g81 = true := rfl

def c1_t81 : BernTree := .leafNeg
set_option maxHeartbeats 1000000 in
private theorem c1_ok_81 : checkBernTreeFast 15 BIAS1 c1_t81 c1_g81 = true := rfl
theorem c1_neg_81 : GridNeg 15 BIAS1 c1_g81 :=
  checkBernTreeFast_sound 15 BIAS1 c1_t81 c1_g81 (checkGridWF_sound 15 c1_g81 c1_wf_81) c1_ok_81

theorem c1_wf_82 : checkGridWF 15 c1_g82 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_82 : radSplitGridNat c1_g82 = (c1_g80, c1_g81) := rfl

theorem c1_wf_88 : checkGridWF 15 c1_g88 = true := rfl

set_option maxHeartbeats 1000000 in
theorem c1_sp_88 : radSplitGridNat c1_g88 = (c1_g70, c1_g87) := rfl


end Tet
