import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_22_414 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_414 : first 15 22 414 = true := by
  apply first_of_domain (ys := ys15_22_414) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_350 : List Nat := [414, 410, 400, 390, 386, 380, 370, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_350 : first 15 22 350 = true := by
  apply first_of_domain (ys := ys15_22_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_287 : List Nat := [372, 365, 357, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_287 : first 15 22 287 = true := by
  apply first_of_domain (ys := ys15_22_287) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_218 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 230, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_218 : first 15 22 218 = true := by
  apply first_of_domain (ys := ys15_22_218) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_150 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 295, 290, 288, 280, 274, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_150 : first 15 22 150 = true := by
  apply first_of_domain (ys := ys15_22_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_85 : List Nat := [414, 410, 400, 390, 370, 360, 344, 340, 330, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 232, 230, 225, 220, 217, 210, 204, 200, 190, 180, 176, 162, 160, 150, 147, 140, 134, 130, 120, 110, 106, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_85 : first 15 22 85 = true := by
  apply first_of_domain (ys := ys15_22_85) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
