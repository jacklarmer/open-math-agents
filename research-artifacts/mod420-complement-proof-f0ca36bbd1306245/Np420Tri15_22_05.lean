import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_22_380 : List Nat := [414, 410, 400, 390, 386]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_380 : first 15 22 380 = true := by
  apply first_of_domain (ys := ys15_22_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_316 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_316 : first 15 22 316 = true := by
  apply first_of_domain (ys := ys15_22_316) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_250 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_250 : first 15 22 250 = true := by
  apply first_of_domain (ys := ys15_22_250) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_190 : List Nat := [414, 410, 400, 390, 386, 372, 370, 360, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 270, 250, 246, 240, 232, 225, 220, 218, 210, 204, 200]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_190 : first 15 22 190 = true := by
  apply first_of_domain (ys := ys15_22_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_130 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 316, 310, 302, 300, 295, 288, 280, 274, 270, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_130 : first 15 22 130 = true := by
  apply first_of_domain (ys := ys15_22_130) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_64 : List Nat := [414, 410, 390, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 162, 160, 150, 148, 140, 134, 130, 120, 110, 100, 92, 90, 85, 80, 78, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_64 : first 15 22 64 = true := by
  apply first_of_domain (ys := ys15_22_64) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
