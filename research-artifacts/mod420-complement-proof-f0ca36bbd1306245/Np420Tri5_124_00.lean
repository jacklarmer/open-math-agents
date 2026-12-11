import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_124_418 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_418 : first 5 124 418 = true := by
  apply first_of_domain (ys := ys5_124_418) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_350 : List Nat := [418, 410, 404, 400, 390, 380, 370, 362, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_350 : first 5 124 350 = true := by
  apply first_of_domain (ys := ys5_124_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_280 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 329, 320, 310, 300, 292, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_280 : first 5 124 280 = true := by
  apply first_of_domain (ys := ys5_124_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_215 : List Nat := [418, 410, 404, 400, 399, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 330, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 259, 250, 240, 236, 230, 222]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_215 : first 5 124 215 = true := by
  apply first_of_domain (ys := ys5_124_215) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_150 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 292, 290, 278, 260, 250, 240, 236, 230, 220, 215, 210, 208, 200, 194, 190, 180, 170, 160, 152]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_150 : first 5 124 150 = true := by
  apply first_of_domain (ys := ys5_124_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_75 : List Nat := [418, 410, 404, 400, 390, 380, 370, 362, 348, 334, 330, 329, 320, 310, 300, 290, 285, 280, 278, 270, 264, 260, 259, 250, 240, 230, 222, 215, 210, 208, 200, 190, 180, 170, 166, 160, 152, 140, 138, 130, 120, 110, 100, 90, 82]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_75 : first 5 124 75 = true := by
  apply first_of_domain (ys := ys5_124_75) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
