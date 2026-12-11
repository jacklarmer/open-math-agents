import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_124_399 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_399 : first 5 124 399 = true := by
  apply first_of_domain (ys := ys5_124_399) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_330 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_330 : first 5 124 330 = true := by
  apply first_of_domain (ys := ys5_124_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_260 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 350, 348, 340, 334, 330, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_260 : first 5 124 260 = true := by
  apply first_of_domain (ys := ys5_124_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_194 : List Nat := [418, 410, 404, 400, 399, 390, 380, 376, 370, 362, 348, 340, 334, 330, 329, 320, 310, 300, 292, 290, 285, 280, 278, 270, 260, 250, 240, 230, 222, 220, 215, 210, 208, 200]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_194 : first 5 124 194 = true := by
  apply first_of_domain (ys := ys5_124_194) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_130 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 292, 280, 278, 270, 264, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 160, 152, 150, 145, 140, 138]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_130 : first 5 124 130 = true := by
  apply first_of_domain (ys := ys5_124_130) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_54 : List Nat := [418, 410, 400, 390, 380, 370, 362, 348, 340, 334, 330, 329, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 259, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 120, 110, 100, 96, 90, 82, 68, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_54 : first 5 124 54 = true := by
  apply first_of_domain (ys := ys5_124_54) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
