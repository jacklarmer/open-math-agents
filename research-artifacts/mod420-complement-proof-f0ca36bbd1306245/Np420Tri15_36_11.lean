import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_36_350 : List Nat := [410, 400, 390, 380, 372, 370, 360, 358]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_350 : first 15 36 350 = true := by
  apply first_of_domain (ys := ys15_36_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_288 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_288 : first 15 36 288 = true := by
  apply first_of_domain (ys := ys15_36_288) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_220 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_220 : first 15 36 220 = true := by
  apply first_of_domain (ys := ys15_36_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_155 : List Nat := [410, 400, 390, 386, 380, 372, 371, 370, 365, 360, 350, 344, 340, 330, 320, 302, 300, 290, 288, 270, 260, 246, 240, 232, 231, 230, 225, 220, 218, 210, 204, 200, 190, 180, 162, 160]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_155 : first 15 36 155 = true := by
  apply first_of_domain (ys := ys15_36_155) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_90 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 358, 350, 344, 340, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 100, 92]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_90 : first 15 36 90 = true := by
  apply first_of_domain (ys := ys15_36_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_8 : List Nat := [410, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 92, 90, 80, 78, 70, 60, 50, 40, 20, 10]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_8 : first 15 36 8 = true := by
  apply first_of_domain (ys := ys15_36_8) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
