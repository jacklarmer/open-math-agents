import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_22_372 : List Nat := [414, 410, 400, 390, 386]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_372 : first 15 22 372 = true := by
  apply first_of_domain (ys := ys15_22_372) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_310 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_310 : first 15 22 310 = true := by
  apply first_of_domain (ys := ys15_22_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_246 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_246 : first 15 22 246 = true := by
  apply first_of_domain (ys := ys15_22_246) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_180 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 260, 250, 246, 232, 230, 220, 210, 204, 200, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_180 : first 15 22 180 = true := by
  apply first_of_domain (ys := ys15_22_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_120 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 340, 320, 316, 310, 302, 295, 290, 288, 280, 274, 270, 260, 250, 246, 232, 230, 220, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_120 : first 15 22 120 = true := by
  apply first_of_domain (ys := ys15_22_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_60 : List Nat := [414, 410, 400, 386, 380, 372, 370, 365, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 110, 106, 100, 92, 90, 85, 80, 78, 70, 64]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_60 : first 15 22 60 = true := by
  apply first_of_domain (ys := ys15_22_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
