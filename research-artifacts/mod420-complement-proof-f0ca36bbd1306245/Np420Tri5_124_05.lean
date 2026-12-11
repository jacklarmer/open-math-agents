import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_124_390 : List Nat := [418, 410, 404, 400]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_390 : first 5 124 390 = true := by
  apply first_of_domain (ys := ys5_124_390) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_329 : List Nat := [404, 399, 355, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_329 : first 5 124 329 = true := by
  apply first_of_domain (ys := ys5_124_329) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_259 : List Nat := [355, 350, 334, 329]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_259 : first 5 124 259 = true := by
  apply first_of_domain (ys := ys5_124_259) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_190 : List Nat := [418, 410, 404, 400, 390, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 236, 222, 220, 215, 210, 208, 200, 194]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_190 : first 5 124 190 = true := by
  apply first_of_domain (ys := ys5_124_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_120 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 350, 348, 340, 334, 330, 320, 292, 290, 285, 280, 278, 270, 264, 260, 250, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_120 : first 5 124 120 = true := by
  apply first_of_domain (ys := ys5_124_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_50 : List Nat := [418, 410, 404, 400, 390, 376, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 140, 138, 130, 120, 110, 96, 90, 82, 80, 75, 70, 68, 60, 54]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_50 : first 5 124 50 = true := by
  apply first_of_domain (ys := ys5_124_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
