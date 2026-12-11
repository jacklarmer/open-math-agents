import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_26_400 : List Nat := [418, 410]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_400 : first 5 26 400 = true := by
  apply first_of_domain (ys := ys5_26_400) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_334 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 348, 340]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_334 : first 5 26 334 = true := by
  apply first_of_domain (ys := ys5_26_334) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_270 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_270 : first 5 26 270 = true := by
  apply first_of_domain (ys := ys5_26_270) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_208 : List Nat := [418, 410, 400, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 280, 278, 270, 260, 250, 240, 236, 230, 220, 215, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_208 : first 5 26 208 = true := by
  apply first_of_domain (ys := ys5_26_208) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_140 : List Nat := [418, 410, 400, 390, 380, 376, 371, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 300, 292, 278, 270, 260, 250, 240, 236, 231, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 160, 152, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_140 : first 5 26 140 = true := by
  apply first_of_domain (ys := ys5_26_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_75 : List Nat := [410, 400, 390, 380, 370, 362, 348, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 231, 230, 222, 215, 210, 208, 200, 190, 180, 170, 166, 161, 160, 152, 140, 138, 130, 120, 110, 100, 90, 82]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_75 : first 5 26 75 = true := by
  apply first_of_domain (ys := ys5_26_75) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
