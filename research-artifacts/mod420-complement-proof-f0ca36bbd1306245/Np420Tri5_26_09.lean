import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_26_360 : List Nat := [418, 410, 400, 390, 380, 370, 362]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_360 : first 5 26 360 = true := by
  apply first_of_domain (ys := ys5_26_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_292 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_292 : first 5 26 292 = true := by
  apply first_of_domain (ys := ys5_26_292) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_230 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_230 : first 5 26 230 = true := by
  apply first_of_domain (ys := ys5_26_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_161 : List Nat := [376, 371, 355, 350, 236, 231, 215, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_161 : first 5 26 161 = true := by
  apply first_of_domain (ys := ys5_26_161) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_96 : List Nat := [418, 410, 400, 390, 380, 370, 362, 348, 340, 330, 320, 310, 306, 301, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 231, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_96 : first 5 26 96 = true := by
  apply first_of_domain (ys := ys5_26_96) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_30 : List Nat := [418, 410, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96, 90, 82, 80, 75, 70, 68, 54, 50, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_30 : first 5 26 30 = true := by
  apply first_of_domain (ys := ys5_26_30) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
