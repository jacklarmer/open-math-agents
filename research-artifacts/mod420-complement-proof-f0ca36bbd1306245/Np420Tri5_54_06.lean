import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_54_380 : List Nat := [418, 410, 404, 400, 390]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_380 : first 5 54 380 = true := by
  apply first_of_domain (ys := ys5_54_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_54_310 : List Nat := [418, 410, 404, 400, 390, 380, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_310 : first 5 54 310 = true := by
  apply first_of_domain (ys := ys5_54_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_54_250 : List Nat := [418, 410, 404, 400, 390, 380, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 270, 264, 260]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_250 : first 5 54 250 = true := by
  apply first_of_domain (ys := ys5_54_250) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_54_189 : List Nat := [404, 399, 355, 350, 264, 259, 215, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_189 : first 5 54 189 = true := by
  apply first_of_domain (ys := ys5_54_189) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_54_120 : List Nat := [418, 410, 404, 400, 390, 380, 370, 362, 360, 350, 348, 340, 334, 330, 320, 292, 290, 285, 280, 278, 270, 264, 260, 250, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_120 : first 5 54 120 = true := by
  apply first_of_domain (ys := ys5_54_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_54_50 : List Nat := [418, 410, 404, 400, 390, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 140, 138, 130, 124, 120, 110, 90, 82, 80, 75, 70, 68, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_54_50 : first 5 54 50 = true := by
  apply first_of_domain (ys := ys5_54_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
