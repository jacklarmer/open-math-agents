import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_68_370 : List Nat := [418, 410, 404, 400, 390, 380, 376]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_370 : first 5 68 370 = true := by
  apply first_of_domain (ys := ys5_68_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_300 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_300 : first 5 68 300 = true := by
  apply first_of_domain (ys := ys5_68_300) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_236 : List Nat := [418, 410, 400, 390, 380, 376, 370, 360, 355, 350, 348, 340, 334, 330, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_236 : first 5 68 236 = true := by
  apply first_of_domain (ys := ys5_68_236) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_170 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 360, 355, 350, 348, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_170 : first 5 68 170 = true := by
  apply first_of_domain (ys := ys5_68_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_110 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 360, 355, 350, 348, 340, 334, 330, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 210, 208, 200, 194, 190, 180, 170, 166, 160, 150, 145, 140, 138, 130, 124, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_110 : first 5 68 110 = true := by
  apply first_of_domain (ys := ys5_68_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_30 : List Nat := [418, 410, 404, 380, 376, 370, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96, 90, 82, 80, 75, 70, 54, 50, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_30 : first 5 68 30 = true := by
  apply first_of_domain (ys := ys5_68_30) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
