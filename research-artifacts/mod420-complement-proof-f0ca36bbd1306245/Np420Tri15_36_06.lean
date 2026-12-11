import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_36_371 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_371 : first 15 36 371 = true := by
  apply first_of_domain (ys := ys15_36_371) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_302 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_302 : first 15 36 302 = true := by
  apply first_of_domain (ys := ys15_36_302) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_240 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 280, 274, 270, 260, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_240 : first 15 36 240 = true := by
  apply first_of_domain (ys := ys15_36_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_176 : List Nat := [410, 400, 390, 386, 380, 372, 371, 370, 365, 360, 358, 350, 344, 340, 330, 320, 302, 300, 290, 288, 270, 260, 250, 246, 240, 232, 231, 230, 225, 220, 218, 210, 204, 200, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_176 : first 15 36 176 = true := by
  apply first_of_domain (ys := ys15_36_176) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_110 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 330, 320, 316, 302, 300, 290, 288, 280, 270, 260, 250, 246, 240, 232, 230, 225, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_110 : first 15 36 110 = true := by
  apply first_of_domain (ys := ys15_36_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_50 : List Nat := [410, 390, 386, 380, 372, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 92, 90, 80, 78, 70, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_50 : first 15 36 50 = true := by
  apply first_of_domain (ys := ys15_36_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
