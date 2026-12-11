import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_12_350 : List Nat := [410, 404, 400, 390, 380, 376, 370, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_350 : first 5 12 350 = true := by
  apply first_of_domain (ys := ys5_12_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_285 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 357, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_285 : first 5 12 285 = true := by
  apply first_of_domain (ys := ys5_12_285) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_217 : List Nat := [362, 357, 355, 350, 292, 287, 285, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_217 : first 5 12 217 = true := by
  apply first_of_domain (ys := ys5_12_217) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_150 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 290, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_150 : first 5 12 150 = true := by
  apply first_of_domain (ys := ys5_12_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_82 : List Nat := [410, 404, 400, 390, 380, 376, 370, 340, 334, 330, 320, 310, 306, 300, 292, 290, 287, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 217, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_82 : first 5 12 82 = true := by
  apply first_of_domain (ys := ys5_12_82) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_20 : List Nat := [404, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96, 90, 82, 80, 75, 70, 68, 60, 54, 50, 30, 26]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_20 : first 5 12 20 = true := by
  apply first_of_domain (ys := ys5_12_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
