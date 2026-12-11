import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_124_376 : List Nat := [418, 410, 404, 400, 390, 380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_376 : first 5 124 376 = true := by
  apply first_of_domain (ys := ys5_124_376) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_310 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_310 : first 5 124 310 = true := by
  apply first_of_domain (ys := ys5_124_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_240 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_240 : first 5 124 240 = true := by
  apply first_of_domain (ys := ys5_124_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_180 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 350, 348, 340, 334, 330, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 230, 222, 220, 215, 210, 208, 200, 194, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_180 : first 5 124 180 = true := by
  apply first_of_domain (ys := ys5_124_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_100 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_100 : first 5 124 100 = true := by
  apply first_of_domain (ys := ys5_124_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_40 : List Nat := [418, 410, 404, 400, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 120, 110, 100, 96, 90, 82, 70, 68, 60, 54, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_40 : first 5 124 40 = true := by
  apply first_of_domain (ys := ys5_124_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
