import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_82_355 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 357]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_355 : first 5 82 355 = true := by
  apply first_of_domain (ys := ys5_82_355) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_285 : List Nat := [418, 410, 404, 400, 390, 380, 370, 360, 355, 350, 340, 334, 330, 320, 310, 306, 300, 292, 287]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_285 : first 5 82 285 = true := by
  apply first_of_domain (ys := ys5_82_285) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_217 : List Nat := [355, 350, 292, 287]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_217 : first 5 82 217 = true := by
  apply first_of_domain (ys := ys5_82_217) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_150 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 360, 355, 350, 340, 334, 330, 320, 310, 306, 292, 290, 278, 264, 260, 250, 240, 236, 230, 220, 215, 210, 200, 194, 190, 180, 170, 166, 160, 152]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_150 : first 5 82 150 = true := by
  apply first_of_domain (ys := ys5_82_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_80 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_80 : first 5 82 80 = true := by
  apply first_of_domain (ys := ys5_82_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_7 : List Nat := [362, 292, 287, 285, 280, 222, 217, 215, 210, 147, 145, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_7 : first 5 82 7 = true := by
  apply first_of_domain (ys := ys5_82_7) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
