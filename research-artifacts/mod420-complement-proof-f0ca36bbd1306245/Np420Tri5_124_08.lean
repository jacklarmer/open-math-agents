import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_124_370 : List Nat := [418, 410, 404, 400, 390, 380, 376]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_370 : first 5 124 370 = true := by
  apply first_of_domain (ys := ys5_124_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_300 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_300 : first 5 124 300 = true := by
  apply first_of_domain (ys := ys5_124_300) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_236 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 340, 334, 330, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_236 : first 5 124 236 = true := by
  apply first_of_domain (ys := ys5_124_236) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_170 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 334, 330, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_170 : first 5 124 170 = true := by
  apply first_of_domain (ys := ys5_124_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_96 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 330, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 208, 194, 190, 180, 170, 166, 160, 150, 145, 140, 138, 130, 120, 110, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_96 : first 5 124 96 = true := by
  apply first_of_domain (ys := ys5_124_96) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_30 : List Nat := [418, 410, 404, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 120, 110, 100, 96, 90, 82, 80, 75, 70, 68, 54, 50, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_30 : first 5 124 30 = true := by
  apply first_of_domain (ys := ys5_124_30) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
