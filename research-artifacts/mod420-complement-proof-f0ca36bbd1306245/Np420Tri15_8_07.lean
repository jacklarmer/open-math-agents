import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_8_370 : List Nat := [414, 410, 400, 390, 386, 380, 372]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_370 : first 15 8 370 = true := by
  apply first_of_domain (ys := ys15_8_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_302 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_302 : first 15 8 302 = true := by
  apply first_of_domain (ys := ys15_8_302) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_240 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_240 : first 15 8 240 = true := by
  apply first_of_domain (ys := ys15_8_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_176 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 270, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_176 : first 15 8 176 = true := by
  apply first_of_domain (ys := ys15_8_176) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_110 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 330, 320, 316, 300, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_110 : first 15 8 110 = true := by
  apply first_of_domain (ys := ys15_8_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_50 : List Nat := [414, 410, 390, 380, 372, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 90, 80, 78, 70, 64, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_50 : first 15 8 50 = true := by
  apply first_of_domain (ys := ys15_8_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
