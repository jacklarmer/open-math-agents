import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_22_410 : List Nat := [414]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_410 : first 15 22 410 = true := by
  apply first_of_domain (ys := ys15_22_410) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_344 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_344 : first 15 22 344 = true := by
  apply first_of_domain (ys := ys15_22_344) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_280 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 357, 350, 344, 340, 330, 320, 316, 310, 300, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_280 : first 15 22 280 = true := by
  apply first_of_domain (ys := ys15_22_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_217 : List Nat := [372, 365, 357, 350, 302, 295, 287, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_217 : first 15 22 217 = true := by
  apply first_of_domain (ys := ys15_22_217) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_148 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 300, 290, 288, 270, 260, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 162, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_148 : first 15 22 148 = true := by
  apply first_of_domain (ys := ys15_22_148) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_80 : List Nat := [414, 410, 400, 390, 386, 380, 372, 365, 360, 358, 350, 344, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 220, 210, 204, 200, 190, 180, 176, 170, 162, 155, 150, 148, 140, 134, 130, 120, 110, 106, 100, 92, 90, 85]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_80 : first 15 22 80 = true := by
  apply first_of_domain (ys := ys15_22_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
