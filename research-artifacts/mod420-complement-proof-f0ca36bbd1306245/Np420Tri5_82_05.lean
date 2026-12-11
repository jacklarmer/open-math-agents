import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_82_380 : List Nat := [418, 410, 404, 400, 390]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_380 : first 5 82 380 = true := by
  apply first_of_domain (ys := ys5_82_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_310 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 340, 334, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_310 : first 5 82 310 = true := by
  apply first_of_domain (ys := ys5_82_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_250 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 340, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_250 : first 5 82 250 = true := by
  apply first_of_domain (ys := ys5_82_250) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_190 : List Nat := [418, 410, 404, 400, 390, 376, 370, 362, 360, 355, 350, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 236, 222, 220, 215, 210, 208, 200, 194]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_190 : first 5 82 190 = true := by
  apply first_of_domain (ys := ys5_82_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_124 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 340, 334, 330, 320, 310, 300, 292, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 160, 152, 150, 145, 140, 138, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_124 : first 5 82 124 = true := by
  apply first_of_domain (ys := ys5_82_124) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_50 : List Nat := [418, 410, 404, 400, 390, 376, 362, 360, 355, 350, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 140, 138, 130, 124, 120, 110, 96, 90, 80, 75, 70, 60, 54]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_50 : first 5 82 50 = true := by
  apply first_of_domain (ys := ys5_82_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
