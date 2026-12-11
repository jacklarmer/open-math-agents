import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_22_370 : List Nat := [414, 410, 400, 390, 386, 380, 372]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_370 : first 15 22 370 = true := by
  apply first_of_domain (ys := ys15_22_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_302 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 357, 350, 344, 340, 330, 320, 316]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_302 : first 15 22 302 = true := by
  apply first_of_domain (ys := ys15_22_302) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_240 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_240 : first 15 22 240 = true := by
  apply first_of_domain (ys := ys15_22_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_176 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 320, 316, 302, 300, 290, 280, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_176 : first 15 22 176 = true := by
  apply first_of_domain (ys := ys15_22_176) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_110 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 330, 320, 316, 302, 300, 290, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_110 : first 15 22 110 = true := by
  apply first_of_domain (ys := ys15_22_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_50 : List Nat := [410, 390, 386, 380, 372, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 92, 90, 80, 70, 64, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_50 : first 15 22 50 = true := by
  apply first_of_domain (ys := ys15_22_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
