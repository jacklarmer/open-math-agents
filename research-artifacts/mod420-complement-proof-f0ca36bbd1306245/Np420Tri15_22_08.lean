import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_22_365 : List Nat := [414, 410, 400, 390, 386, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_365 : first 15 22 365 = true := by
  apply first_of_domain (ys := ys15_22_365) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_300 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_300 : first 15 22 300 = true := by
  apply first_of_domain (ys := ys15_22_300) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_232 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 357, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 287, 280, 274, 270, 260, 250, 246]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_232 : first 15 22 232 = true := by
  apply first_of_domain (ys := ys15_22_232) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_170 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 330, 320, 310, 300, 290, 274, 270, 260, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_170 : first 15 22 170 = true := by
  apply first_of_domain (ys := ys15_22_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_106 : List Nat := [414, 410, 400, 390, 386, 372, 370, 360, 350, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_106 : first 15 22 106 = true := by
  apply first_of_domain (ys := ys15_22_106) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_40 : List Nat := [414, 400, 390, 386, 372, 370, 360, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 100, 92, 90, 85, 78, 70, 64, 60, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_40 : first 15 22 40 = true := by
  apply first_of_domain (ys := ys15_22_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
