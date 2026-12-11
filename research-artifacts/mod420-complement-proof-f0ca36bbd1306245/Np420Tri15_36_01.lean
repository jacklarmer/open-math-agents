import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_36_400 : List Nat := [410]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_400 : first 15 36 400 = true := by
  apply first_of_domain (ys := ys15_36_400) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_340 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_340 : first 15 36 340 = true := by
  apply first_of_domain (ys := ys15_36_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_274 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 302, 300, 290, 288]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_274 : first 15 36 274 = true := by
  apply first_of_domain (ys := ys15_36_274) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_210 : List Nat := [410, 400, 390, 386, 380, 372, 371, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 301, 300, 295, 290, 288, 280, 274, 270, 260, 250, 232, 230, 220, 218]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_210 : first 15 36 210 = true := by
  apply first_of_domain (ys := ys15_36_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_148 : List Nat := [410, 400, 390, 386, 372, 370, 360, 358, 350, 340, 330, 320, 316, 310, 300, 295, 290, 288, 280, 274, 270, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_148 : first 15 36 148 = true := by
  apply first_of_domain (ys := ys15_36_148) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_80 : List Nat := [410, 400, 390, 386, 380, 372, 365, 360, 358, 350, 344, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 220, 218, 210, 200, 190, 180, 176, 170, 162, 155, 150, 148, 140, 134, 130, 120, 110, 106, 100, 92, 90, 85]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_80 : first 15 36 80 = true := by
  apply first_of_domain (ys := ys15_36_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
