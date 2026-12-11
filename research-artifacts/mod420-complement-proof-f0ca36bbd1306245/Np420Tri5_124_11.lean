import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_124_355 : List Nat := [418, 410, 404, 400, 399, 390, 380, 370, 362]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_355 : first 5 124 355 = true := by
  apply first_of_domain (ys := ys5_124_355) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_285 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 329, 320, 310, 300, 292]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_285 : first 5 124 285 = true := by
  apply first_of_domain (ys := ys5_124_285) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_220 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 330, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_220 : first 5 124 220 = true := by
  apply first_of_domain (ys := ys5_124_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_152 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 300, 292, 290, 285, 280, 270, 264, 260, 250, 240, 236, 230, 222, 210, 208, 200, 194, 190, 170, 166, 160]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_152 : first 5 124 152 = true := by
  apply first_of_domain (ys := ys5_124_152) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_80 : List Nat := [418, 410, 404, 400, 390, 380, 370, 362, 360, 348, 334, 330, 320, 310, 300, 290, 285, 280, 278, 270, 264, 260, 250, 240, 230, 222, 220, 215, 210, 208, 200, 190, 180, 170, 166, 152, 150, 145, 140, 138, 130, 120, 110, 100, 96, 90, 82]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_80 : first 5 124 80 = true := by
  apply first_of_domain (ys := ys5_124_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_12 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 350, 348, 340, 334, 330, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 120, 110, 100, 96, 90, 82, 80, 75, 70, 68, 60, 54, 50, 40, 30, 26, 20]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_12 : first 5 124 12 = true := by
  apply first_of_domain (ys := ys5_124_12) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
