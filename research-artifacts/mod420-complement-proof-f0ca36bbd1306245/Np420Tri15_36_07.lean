import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_36_370 : List Nat := [410, 400, 390, 386, 380, 372]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_370 : first 15 36 370 = true := by
  apply first_of_domain (ys := ys15_36_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_301 : List Nat := [386, 371, 365, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_301 : first 15 36 301 = true := by
  apply first_of_domain (ys := ys15_36_301) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_232 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 250, 246]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_232 : first 15 36 232 = true := by
  apply first_of_domain (ys := ys15_36_232) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_170 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 350, 344, 330, 320, 310, 302, 300, 290, 288, 270, 260, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_170 : first 15 36 170 = true := by
  apply first_of_domain (ys := ys15_36_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_106 : List Nat := [410, 400, 390, 372, 370, 360, 358, 340, 330, 320, 316, 310, 302, 301, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 231, 230, 225, 220, 218, 210, 204, 200, 190, 180, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_106 : first 15 36 106 = true := by
  apply first_of_domain (ys := ys15_36_106) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_40 : List Nat := [400, 390, 386, 372, 370, 360, 358, 350, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 100, 92, 90, 85, 78, 70, 64, 60, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_40 : first 15 36 40 = true := by
  apply first_of_domain (ys := ys15_36_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
