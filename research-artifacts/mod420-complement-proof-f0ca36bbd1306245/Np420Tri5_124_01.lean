import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_124_410 : List Nat := [418]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_410 : first 5 124 410 = true := by
  apply first_of_domain (ys := ys5_124_410) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_348 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_348 : first 5 124 348 = true := by
  apply first_of_domain (ys := ys5_124_348) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_278 : List Nat := [418, 410, 404, 400, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 300, 292, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_278 : first 5 124 278 = true := by
  apply first_of_domain (ys := ys5_124_278) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_210 : List Nat := [418, 410, 404, 400, 399, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 330, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 259, 250, 240, 236, 230, 222]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_210 : first 5 124 210 = true := by
  apply first_of_domain (ys := ys5_124_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_145 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 329, 320, 310, 300, 292, 278, 260, 250, 240, 236, 230, 220, 215, 210, 208, 200, 194, 190, 189, 180, 170, 160, 152]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_145 : first 5 124 145 = true := by
  apply first_of_domain (ys := ys5_124_145) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_124_70 : List Nat := [418, 410, 404, 400, 399, 390, 380, 370, 362, 348, 340, 334, 330, 329, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 230, 222, 220, 215, 210, 208, 200, 190, 180, 170, 166, 160, 152, 150, 145, 138, 130, 120, 110, 100, 96, 90, 82, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_124_70 : first 5 124 70 = true := by
  apply first_of_domain (ys := ys5_124_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
