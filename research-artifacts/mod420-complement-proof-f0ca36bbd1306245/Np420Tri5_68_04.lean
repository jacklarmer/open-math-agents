import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_68_400 : List Nat := [418, 410, 404]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_400 : first 5 68 400 = true := by
  apply first_of_domain (ys := ys5_68_400) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_330 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 360, 355, 350, 348, 340, 334]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_330 : first 5 68 330 = true := by
  apply first_of_domain (ys := ys5_68_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_264 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 350, 348, 340, 334, 330, 320, 310, 306, 300, 290, 285, 280, 278, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_264 : first 5 68 264 = true := by
  apply first_of_domain (ys := ys5_68_264) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_200 : List Nat := [418, 410, 404, 390, 380, 376, 370, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 222, 210, 208]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_200 : first 5 68 200 = true := by
  apply first_of_domain (ys := ys5_68_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_133 : List Nat := [413, 348, 343, 285, 280, 278, 273, 215, 210, 208, 145, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_133 : first 5 68 133 = true := by
  apply first_of_domain (ys := ys5_68_133) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_68_60 : List Nat := [418, 410, 404, 400, 390, 380, 376, 350, 348, 340, 334, 330, 320, 310, 306, 300, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 110, 100, 96, 90, 82, 80, 75, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_68_60 : first 5 68 60 = true := by
  apply first_of_domain (ys := ys5_68_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
