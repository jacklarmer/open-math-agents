import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_82_400 : List Nat := [418, 410, 404]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_400 : first 5 82 400 = true := by
  apply first_of_domain (ys := ys5_82_400) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_330 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 340, 334]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_330 : first 5 82 330 = true := by
  apply first_of_domain (ys := ys5_82_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_264 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 340, 334, 330, 310, 306, 300, 292, 280, 278, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_264 : first 5 82 264 = true := by
  apply first_of_domain (ys := ys5_82_264) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_200 : List Nat := [418, 410, 404, 390, 380, 376, 370, 362, 360, 355, 350, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 222, 210, 208]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_200 : first 5 82 200 = true := by
  apply first_of_domain (ys := ys5_82_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_138 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 340, 334, 330, 320, 310, 306, 300, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 208, 190, 180, 170, 166, 160, 152, 150, 145, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_138 : first 5 82 138 = true := by
  apply first_of_domain (ys := ys5_82_138) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_60 : List Nat := [418, 410, 404, 400, 390, 380, 376, 362, 350, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 110, 100, 96, 90, 80, 75, 70, 68]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_60 : first 5 82 60 = true := by
  apply first_of_domain (ys := ys5_82_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
