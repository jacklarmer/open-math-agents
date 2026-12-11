import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_8_400 : List Nat := [414, 410]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_400 : first 15 8 400 = true := by
  apply first_of_domain (ys := ys15_8_400) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_340 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_340 : first 15 8 340 = true := by
  apply first_of_domain (ys := ys15_8_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_273 : List Nat := [365, 358, 350, 343]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_273 : first 15 8 273 = true := by
  apply first_of_domain (ys := ys15_8_273) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_204 : List Nat := [414, 410, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 230, 220, 218, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_204 : first 15 8 204 = true := by
  apply first_of_domain (ys := ys15_8_204) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_140 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 343, 340, 330, 320, 316, 300, 290, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 203, 200, 190, 180, 176, 170, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_140 : first 15 8 140 = true := by
  apply first_of_domain (ys := ys15_8_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_78 : List Nat := [414, 410, 400, 390, 386, 370, 360, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 273, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 203, 200, 190, 180, 176, 170, 162, 160, 155, 150, 140, 134, 130, 120, 110, 106, 92, 90, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_78 : first 15 8 78 = true := by
  apply first_of_domain (ys := ys15_8_78) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
