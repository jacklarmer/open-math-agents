import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_82_360 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_360 : first 5 82 360 = true := by
  apply first_of_domain (ys := ys5_82_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_290 : List Nat := [418, 410, 404, 400, 390, 380, 370, 360, 355, 350, 340, 334, 330, 320, 310, 306, 300, 292]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_290 : first 5 82 290 = true := by
  apply first_of_domain (ys := ys5_82_290) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_222 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 360, 355, 350, 340, 334, 330, 320, 310, 306, 300, 292, 287, 278, 270, 264, 260, 250, 240, 236, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_222 : first 5 82 222 = true := by
  apply first_of_domain (ys := ys5_82_222) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_160 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 340, 334, 330, 310, 306, 300, 292, 290, 285, 280, 278, 264, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_160 : first 5 82 160 = true := by
  apply first_of_domain (ys := ys5_82_160) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_96 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 340, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 140, 138, 130, 124, 120, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_96 : first 5 82 96 = true := by
  apply first_of_domain (ys := ys5_82_96) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_82_20 : List Nat := [418, 404, 390, 380, 376, 370, 362, 360, 355, 350, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96, 90, 80, 75, 70, 68, 60, 54, 50, 30, 26]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_82_20 : first 5 82 20 = true := by
  apply first_of_domain (ys := ys5_82_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
