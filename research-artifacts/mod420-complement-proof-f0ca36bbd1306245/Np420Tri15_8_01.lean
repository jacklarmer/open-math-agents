import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_8_410 : List Nat := [414]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_410 : first 15 8 410 = true := by
  apply first_of_domain (ys := ys15_8_410) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_343 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_343 : first 15 8 343 = true := by
  apply first_of_domain (ys := ys15_8_343) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_274 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_274 : first 15 8 274 = true := by
  apply first_of_domain (ys := ys15_8_274) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_210 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 343, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 273, 270, 260, 250, 246, 230, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_210 : first 15 8 210 = true := by
  apply first_of_domain (ys := ys15_8_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_148 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 343, 340, 330, 320, 316, 300, 290, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 203, 200, 190, 180, 176, 162, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_148 : first 15 8 148 = true := by
  apply first_of_domain (ys := ys15_8_148) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_80 : List Nat := [414, 410, 400, 390, 386, 380, 372, 365, 360, 358, 350, 344, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 230, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 155, 150, 148, 140, 134, 130, 120, 110, 106, 100, 92, 90, 85]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_80 : first 15 8 80 = true := by
  apply first_of_domain (ys := ys15_8_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
