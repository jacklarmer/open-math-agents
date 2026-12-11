import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_26_410 : List Nat := [418]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_410 : first 5 26 410 = true := by
  apply first_of_domain (ys := ys5_26_410) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_340 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_340 : first 5 26 340 = true := by
  apply first_of_domain (ys := ys5_26_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_278 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_278 : first 5 26 278 = true := by
  apply first_of_domain (ys := ys5_26_278) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_210 : List Nat := [418, 410, 400, 390, 380, 376, 371, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 301, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 230, 222]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_210 : first 5 26 210 = true := by
  apply first_of_domain (ys := ys5_26_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_145 : List Nat := [418, 410, 400, 390, 380, 376, 371, 370, 362, 360, 355, 350, 340, 334, 330, 320, 310, 300, 292, 278, 260, 250, 240, 236, 231, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 160, 152]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_145 : first 5 26 145 = true := by
  apply first_of_domain (ys := ys5_26_145) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_80 : List Nat := [410, 400, 390, 380, 370, 362, 360, 348, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 90, 82]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_80 : first 5 26 80 = true := by
  apply first_of_domain (ys := ys5_26_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
