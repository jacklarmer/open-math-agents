import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_22_390 : List Nat := [414, 410, 400]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_390 : first 15 22 390 = true := by
  apply first_of_domain (ys := ys15_22_390) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_330 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_330 : first 15 22 330 = true := by
  apply first_of_domain (ys := ys15_22_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_270 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_270 : first 15 22 270 = true := by
  apply first_of_domain (ys := ys15_22_270) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_204 : List Nat := [414, 410, 400, 390, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 250, 240, 232, 230, 225, 220, 218, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_204 : first 15 22 204 = true := by
  apply first_of_domain (ys := ys15_22_204) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_140 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 357, 350, 344, 340, 330, 320, 316, 300, 290, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 217, 210, 204, 200, 190, 180, 176, 170, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_140 : first 15 22 140 = true := by
  apply first_of_domain (ys := ys15_22_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_77 : List Nat := [357, 302, 295, 287, 280, 232, 225, 217, 210, 162, 155, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_77 : first 15 22 77 = true := by
  apply first_of_domain (ys := ys15_22_77) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
