import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_36_410 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_410 : first 15 36 410 = true := by
  apply first_of_domain (ys := ys15_36_410) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_344 : List Nat := [410, 400, 390, 386, 372, 370, 360, 358]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_344 : first 15 36 344 = true := by
  apply first_of_domain (ys := ys15_36_344) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_280 : List Nat := [410, 400, 390, 386, 380, 372, 371, 370, 365, 360, 358, 350, 344, 340, 330, 320, 310, 302, 300, 290, 288]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_280 : first 15 36 280 = true := by
  apply first_of_domain (ys := ys15_36_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_218 : List Nat := [410, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 302, 300, 290, 288, 280, 270, 260, 250, 246, 240, 230, 225, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_218 : first 15 36 218 = true := by
  apply first_of_domain (ys := ys15_36_218) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_150 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 295, 290, 288, 280, 274, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_150 : first 15 36 150 = true := by
  apply first_of_domain (ys := ys15_36_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_85 : List Nat := [410, 400, 390, 372, 370, 360, 358, 340, 330, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 232, 231, 230, 225, 220, 218, 210, 200, 190, 180, 176, 162, 161, 160, 150, 148, 140, 130, 120, 110, 92, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_85 : first 15 36 85 = true := by
  apply first_of_domain (ys := ys15_36_85) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
