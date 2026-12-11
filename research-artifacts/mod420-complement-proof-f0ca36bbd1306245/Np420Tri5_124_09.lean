import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_124_362 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_362 : first 5 124 362 = true := by
  apply first_of_domain (ys := ys5_124_362) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_292 : List Nat := [418, 410, 404, 400, 390, 380, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_292 : first 5 124 292 = true := by
  apply first_of_domain (ys := ys5_124_292) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_230 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_230 : first 5 124 230 = true := by
  apply first_of_domain (ys := ys5_124_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_166 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 300, 292, 278, 270, 260, 250, 240, 236, 230, 222, 220, 215, 210, 200, 194, 190, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_166 : first 5 124 166 = true := by
  apply first_of_domain (ys := ys5_124_166) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_90 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 334, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 170, 166, 160, 152, 150, 145, 140, 138, 130, 120, 110, 100, 96]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_90 : first 5 124 90 = true := by
  apply first_of_domain (ys := ys5_124_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_26 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 340, 334, 330, 320, 310, 300, 292, 278, 264, 260, 250, 240, 236, 230, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 138, 130, 120, 110, 100, 96, 90, 82, 80, 75, 70, 68, 60, 54, 50, 40, 30]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_26 : first 5 124 26 = true := by
  apply first_of_domain (ys := ys5_124_26) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
