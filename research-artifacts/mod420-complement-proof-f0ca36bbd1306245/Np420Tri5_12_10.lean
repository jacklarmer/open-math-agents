import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_12_355 : List Nat := [410, 404, 400, 390, 380, 376, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_355 : first 5 12 355 = true := by
  apply first_of_domain (ys := ys5_12_355) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_287 : List Nat := [362, 357, 355, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_287 : first 5 12 287 = true := by
  apply first_of_domain (ys := ys5_12_287) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_220 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_220 : first 5 12 220 = true := by
  apply first_of_domain (ys := ys5_12_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_152 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 357, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 270, 264, 260, 250, 240, 236, 230, 222, 220, 217, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_152 : first 5 12 152 = true := by
  apply first_of_domain (ys := ys5_12_152) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_90 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 334, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_90 : first 5 12 90 = true := by
  apply first_of_domain (ys := ys5_12_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_26 : List Nat := [410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96, 90, 82, 80, 75, 70, 68, 60, 54, 50, 30]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_26 : first 5 12 26 = true := by
  apply first_of_domain (ys := ys5_12_26) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
