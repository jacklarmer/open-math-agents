import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_8_414 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_414 : first 15 8 414 = true := by
  apply first_of_domain (ys := ys15_8_414) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_344 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_344 : first 15 8 344 = true := by
  apply first_of_domain (ys := ys15_8_344) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_280 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 343, 340, 330, 320, 316, 310, 300, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_280 : first 15 8 280 = true := by
  apply first_of_domain (ys := ys15_8_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_218 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 343, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 273, 270, 260, 250, 246, 230, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_218 : first 15 8 218 = true := by
  apply first_of_domain (ys := ys15_8_218) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_150 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 295, 290, 288, 280, 274, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_150 : first 15 8 150 = true := by
  apply first_of_domain (ys := ys15_8_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_85 : List Nat := [414, 410, 400, 390, 386, 370, 360, 340, 330, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 230, 225, 220, 218, 210, 204, 203, 200, 190, 180, 176, 160, 150, 148, 140, 134, 133, 130, 120, 110, 106, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_85 : first 15 8 85 = true := by
  apply first_of_domain (ys := ys15_8_85) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
