import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_26_370 : List Nat := [418, 410, 400, 390, 380, 376]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_370 : first 5 26 370 = true := by
  apply first_of_domain (ys := ys5_26_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_301 : List Nat := [376, 371, 355, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_301 : first 5 26 301 = true := by
  apply first_of_domain (ys := ys5_26_301) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_236 : List Nat := [418, 410, 400, 390, 380, 376, 371, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 301, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_236 : first 5 26 236 = true := by
  apply first_of_domain (ys := ys5_26_236) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_170 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_170 : first 5 26 170 = true := by
  apply first_of_domain (ys := ys5_26_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_110 : List Nat := [418, 410, 400, 390, 380, 376, 370, 360, 355, 350, 348, 340, 334, 330, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 210, 208, 200, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_110 : first 5 26 110 = true := by
  apply first_of_domain (ys := ys5_26_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_50 : List Nat := [418, 410, 400, 390, 376, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 140, 138, 130, 120, 110, 96, 90, 82, 80, 75, 70, 68, 60, 54]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_50 : first 5 26 50 = true := by
  apply first_of_domain (ys := ys5_26_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
