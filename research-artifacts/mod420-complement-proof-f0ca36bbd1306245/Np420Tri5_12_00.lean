import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_12_410 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_410 : first 5 12 410 = true := by
  apply first_of_domain (ys := ys5_12_410) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_348 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_348 : first 5 12 348 = true := by
  apply first_of_domain (ys := ys5_12_348) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_280 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 357, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_280 : first 5 12 280 = true := by
  apply first_of_domain (ys := ys5_12_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_215 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 357, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 287, 285, 280, 278, 270, 264, 260, 250, 240, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_215 : first 5 12 215 = true := by
  apply first_of_domain (ys := ys5_12_215) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_147 : List Nat := [362, 357, 355, 350, 222, 217, 215, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_147 : first 5 12 147 = true := by
  apply first_of_domain (ys := ys5_12_147) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_80 : List Nat := [410, 404, 400, 390, 380, 370, 360, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_80 : first 5 12 80 = true := by
  apply first_of_domain (ys := ys5_12_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
