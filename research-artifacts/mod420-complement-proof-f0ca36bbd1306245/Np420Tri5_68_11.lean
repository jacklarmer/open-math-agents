import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_68_350 : List Nat := [410, 404, 400, 390, 380, 376, 370, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_350 : first 5 68 350 = true := by
  apply first_of_domain (ys := ys5_68_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_285 : List Nat := [418, 413, 410, 404, 400, 390, 380, 376, 370, 360, 355, 350, 340, 330, 320, 310, 306, 300, 292]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_285 : first 5 68 285 = true := by
  apply first_of_domain (ys := ys5_68_285) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_220 : List Nat := [418, 410, 400, 390, 380, 376, 370, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 270, 264, 260, 250, 240, 236, 230, 222]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_220 : first 5 68 220 = true := by
  apply first_of_domain (ys := ys5_68_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_152 : List Nat := [418, 410, 400, 390, 380, 376, 370, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 270, 264, 260, 250, 240, 230, 222, 208, 194, 190, 180, 170, 166, 160]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_152 : first 5 68 152 = true := by
  apply first_of_domain (ys := ys5_68_152) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_90 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 360, 355, 350, 348, 334, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_90 : first 5 68 90 = true := by
  apply first_of_domain (ys := ys5_68_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_12 : List Nat := [410, 404, 400, 390, 380, 370, 348, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 120, 110, 100, 96, 90, 82, 60, 54, 50, 40, 30, 26, 20]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_12 : first 5 68 12 = true := by
  apply first_of_domain (ys := ys5_68_12) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
