import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_26_371 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_371 : first 5 26 371 = true := by
  apply first_of_domain (ys := ys5_26_371) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_306 : List Nat := [418, 410, 400, 390, 380, 376, 371, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_306 : first 5 26 306 = true := by
  apply first_of_domain (ys := ys5_26_306) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_240 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_240 : first 5 26 240 = true := by
  apply first_of_domain (ys := ys5_26_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_180 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 350, 348, 340, 330, 320, 310, 306, 300, 290, 285, 280, 278, 270, 264, 260, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_180 : first 5 26 180 = true := by
  apply first_of_domain (ys := ys5_26_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_120 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 350, 348, 340, 330, 320, 306, 292, 290, 285, 280, 278, 270, 264, 260, 250, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_120 : first 5 26 120 = true := by
  apply first_of_domain (ys := ys5_26_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_54 : List Nat := [410, 400, 390, 380, 370, 362, 348, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96, 90, 68, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_54 : first 5 26 54 = true := by
  apply first_of_domain (ys := ys5_26_54) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
