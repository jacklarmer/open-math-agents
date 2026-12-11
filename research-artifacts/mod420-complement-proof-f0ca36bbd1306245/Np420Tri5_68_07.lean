import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_68_376 : List Nat := [418, 410, 404, 400, 390, 380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_376 : first 5 68 376 = true := by
  apply first_of_domain (ys := ys5_68_376) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_306 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 360, 355, 350, 348, 340, 334, 330, 320, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_306 : first 5 68 306 = true := by
  apply first_of_domain (ys := ys5_68_306) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_240 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_240 : first 5 68 240 = true := by
  apply first_of_domain (ys := ys5_68_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_180 : List Nat := [418, 410, 404, 400, 390, 380, 370, 350, 348, 340, 334, 330, 320, 310, 306, 300, 290, 285, 280, 278, 270, 264, 260, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_180 : first 5 68 180 = true := by
  apply first_of_domain (ys := ys5_68_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_120 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 360, 350, 348, 340, 334, 330, 320, 306, 290, 285, 280, 278, 270, 264, 260, 250, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_120 : first 5 68 120 = true := by
  apply first_of_domain (ys := ys5_68_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_40 : List Nat := [418, 410, 404, 400, 376, 370, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 90, 82, 70, 60, 54, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_40 : first 5 68 40 = true := by
  apply first_of_domain (ys := ys5_68_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
