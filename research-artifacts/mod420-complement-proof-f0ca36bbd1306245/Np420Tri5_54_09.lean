import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_54_360 : List Nat := [418, 410, 400, 390, 380, 370, 362]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_360 : first 5 54 360 = true := by
  apply first_of_domain (ys := ys5_54_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_54_292 : List Nat := [418, 410, 404, 400, 390, 380, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_292 : first 5 54 292 = true := by
  apply first_of_domain (ys := ys5_54_292) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_54_230 : List Nat := [418, 410, 404, 400, 390, 380, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_230 : first 5 54 230 = true := by
  apply first_of_domain (ys := ys5_54_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_54_166 : List Nat := [418, 410, 404, 400, 390, 380, 370, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 270, 260, 250, 240, 236, 230, 222, 208, 194, 190, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_166 : first 5 54 166 = true := by
  apply first_of_domain (ys := ys5_54_166) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_54_100 : List Nat := [418, 410, 404, 400, 390, 380, 370, 362, 360, 355, 350, 348, 340, 334, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_100 : first 5 54 100 = true := by
  apply first_of_domain (ys := ys5_54_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_54_26 : List Nat := [410, 400, 390, 380, 370, 362, 348, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96, 90, 68, 60, 50, 40, 30]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_26 : first 5 54 26 = true := by
  apply first_of_domain (ys := ys5_54_26) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
