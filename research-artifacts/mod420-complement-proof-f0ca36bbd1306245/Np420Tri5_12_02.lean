import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_12_400 : List Nat := [410, 404]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_400 : first 5 12 400 = true := by
  apply first_of_domain (ys := ys5_12_400) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_334 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_334 : first 5 12 334 = true := by
  apply first_of_domain (ys := ys5_12_334) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_270 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_270 : first 5 12 270 = true := by
  apply first_of_domain (ys := ys5_12_270) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_208 : List Nat := [410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_208 : first 5 12 208 = true := by
  apply first_of_domain (ys := ys5_12_208) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_140 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 357, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 270, 264, 260, 250, 240, 236, 230, 222, 220, 217, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_140 : first 5 12 140 = true := by
  apply first_of_domain (ys := ys5_12_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_75 : List Nat := [410, 404, 400, 390, 380, 370, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 217, 215, 210, 200, 194, 190, 180, 170, 166, 160, 152, 147, 140, 130, 124, 120, 110, 100, 96, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_75 : first 5 12 75 = true := by
  apply first_of_domain (ys := ys5_12_75) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
