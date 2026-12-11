import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_78_365 : List Nat := [414, 410, 400, 390, 386, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_365 : first 15 78 365 = true := by
  apply first_of_domain (ys := ys15_78_365) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_300 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_300 : first 15 78 300 = true := by
  apply first_of_domain (ys := ys15_78_300) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_232 : List Nat := [414, 410, 400, 390, 380, 370, 365, 360, 358, 350, 340, 330, 320, 316, 302, 300, 290, 288, 274, 270, 260, 250, 246, 240]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_232 : first 15 78 232 = true := by
  apply first_of_domain (ys := ys15_78_232) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_170 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 360, 350, 344, 330, 320, 316, 310, 302, 300, 290, 288, 274, 270, 260, 246, 240, 230, 225, 220, 210, 204, 200, 190, 180, 176]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_170 : first 15 78 170 = true := by
  apply first_of_domain (ys := ys15_78_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_106 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 232, 230, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 130, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_106 : first 15 78 106 = true := by
  apply first_of_domain (ys := ys15_78_106) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_22 : List Nat := [414, 410, 400, 390, 370, 360, 358, 344, 340, 330, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 130, 120, 110, 106, 92, 90, 80, 64, 60, 50, 40, 36]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_22 : first 15 78 22 = true := by
  apply first_of_domain (ys := ys15_78_22) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
