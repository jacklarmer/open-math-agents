import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_12_370 : List Nat := [410, 404, 400, 390, 380, 376]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_370 : first 5 12 370 = true := by
  apply first_of_domain (ys := ys5_12_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_306 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_306 : first 5 12 306 = true := by
  apply first_of_domain (ys := ys5_12_306) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_240 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_240 : first 5 12 240 = true := by
  apply first_of_domain (ys := ys5_12_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_180 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 350, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 260, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_180 : first 5 12 180 = true := by
  apply first_of_domain (ys := ys5_12_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_120 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 350, 340, 334, 330, 320, 306, 292, 290, 285, 280, 278, 270, 264, 260, 250, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_120 : first 5 12 120 = true := by
  apply first_of_domain (ys := ys5_12_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_54 : List Nat := [410, 404, 400, 380, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 140, 138, 130, 124, 120, 110, 100, 90, 82, 80, 75, 70, 68, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_54 : first 5 12 54 = true := by
  apply first_of_domain (ys := ys5_12_54) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
