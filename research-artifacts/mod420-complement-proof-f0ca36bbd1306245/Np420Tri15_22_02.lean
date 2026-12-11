import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_22_400 : List Nat := [414, 410]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_400 : first 15 22 400 = true := by
  apply first_of_domain (ys := ys15_22_400) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_340 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_340 : first 15 22 340 = true := by
  apply first_of_domain (ys := ys15_22_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_274 : List Nat := [414, 410, 400, 390, 386, 372, 370, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_274 : first 15 22 274 = true := by
  apply first_of_domain (ys := ys15_22_274) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_210 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 357, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 287, 280, 274, 270, 260, 250, 246, 230, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_210 : first 15 22 210 = true := by
  apply first_of_domain (ys := ys15_22_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_147 : List Nat := [372, 365, 357, 350, 232, 225, 217, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_147 : first 15 22 147 = true := by
  apply first_of_domain (ys := ys15_22_147) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_78 : List Nat := [414, 410, 400, 390, 370, 360, 358, 344, 340, 330, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 130, 120, 110, 106, 92, 90, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_78 : first 15 22 78 = true := by
  apply first_of_domain (ys := ys15_22_78) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
