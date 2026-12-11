import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_54_370 : List Nat := [418, 410, 404, 400, 390, 380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_370 : first 5 54 370 = true := by
  apply first_of_domain (ys := ys5_54_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_54_306 : List Nat := [418, 410, 404, 400, 390, 380, 370, 362, 348, 340, 334, 330, 320, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_306 : first 5 54 306 = true := by
  apply first_of_domain (ys := ys5_54_306) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_54_240 : List Nat := [418, 410, 404, 400, 390, 380, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_240 : first 5 54 240 = true := by
  apply first_of_domain (ys := ys5_54_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_54_180 : List Nat := [418, 410, 404, 400, 390, 380, 370, 362, 350, 340, 334, 330, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_180 : first 5 54 180 = true := by
  apply first_of_domain (ys := ys5_54_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_54_119 : List Nat := [399, 334, 329, 285, 280, 264, 259, 215, 210, 194, 145, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_119 : first 5 54 119 = true := by
  apply first_of_domain (ys := ys5_54_119) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_54_40 : List Nat := [418, 410, 404, 400, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96, 90, 82, 70, 60, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_40 : first 5 54 40 = true := by
  apply first_of_domain (ys := ys5_54_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
