import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_82_362 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_362 : first 5 82 362 = true := by
  apply first_of_domain (ys := ys5_82_362) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_292 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 357, 355, 350, 340, 334, 330, 320, 310, 306, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_292 : first 5 82 292 = true := by
  apply first_of_domain (ys := ys5_82_292) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_230 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_230 : first 5 82 230 = true := by
  apply first_of_domain (ys := ys5_82_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_166 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 260, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_166 : first 5 82 166 = true := by
  apply first_of_domain (ys := ys5_82_166) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_100 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 340, 334, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_100 : first 5 82 100 = true := by
  apply first_of_domain (ys := ys5_82_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_26 : List Nat := [418, 410, 400, 380, 376, 370, 362, 360, 355, 350, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 130, 124, 120, 110, 100, 96, 90, 80, 75, 70, 68, 60, 54, 50, 40, 30]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_26 : first 5 82 26 = true := by
  apply first_of_domain (ys := ys5_82_26) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
