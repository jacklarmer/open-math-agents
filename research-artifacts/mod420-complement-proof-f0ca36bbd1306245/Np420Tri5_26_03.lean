import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_26_390 : List Nat := [418, 410, 400]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_390 : first 5 26 390 = true := by
  apply first_of_domain (ys := ys5_26_390) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_330 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_330 : first 5 26 330 = true := by
  apply first_of_domain (ys := ys5_26_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_264 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 278, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_264 : first 5 26 264 = true := by
  apply first_of_domain (ys := ys5_26_264) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_200 : List Nat := [418, 410, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 222, 210, 208]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_200 : first 5 26 200 = true := by
  apply first_of_domain (ys := ys5_26_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_138 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 350, 348, 340, 330, 320, 310, 306, 300, 290, 285, 280, 278, 270, 264, 260, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_138 : first 5 26 138 = true := by
  apply first_of_domain (ys := ys5_26_138) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_70 : List Nat := [418, 410, 400, 390, 380, 370, 362, 348, 340, 330, 320, 310, 306, 301, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 231, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 138, 130, 124, 120, 110, 100, 90, 82, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_70 : first 5 26 70 = true := by
  apply first_of_domain (ys := ys5_26_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
