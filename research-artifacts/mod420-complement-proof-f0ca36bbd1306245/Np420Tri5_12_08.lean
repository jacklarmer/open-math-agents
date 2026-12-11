import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_12_360 : List Nat := [410, 404, 400, 390, 380, 376, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_360 : first 5 12 360 = true := by
  apply first_of_domain (ys := ys5_12_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_292 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 357, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_292 : first 5 12 292 = true := by
  apply first_of_domain (ys := ys5_12_292) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_230 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_230 : first 5 12 230 = true := by
  apply first_of_domain (ys := ys5_12_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_166 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 310, 306, 300, 292, 280, 270, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_166 : first 5 12 166 = true := by
  apply first_of_domain (ys := ys5_12_166) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_100 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_100 : first 5 12 100 = true := by
  apply first_of_domain (ys := ys5_12_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_40 : List Nat := [410, 400, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96, 90, 82, 70, 60, 54, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_40 : first 5 12 40 = true := by
  apply first_of_domain (ys := ys5_12_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
