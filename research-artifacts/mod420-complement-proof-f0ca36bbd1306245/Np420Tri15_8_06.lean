import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_8_372 : List Nat := [414, 410, 400, 390, 386]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_372 : first 15 8 372 = true := by
  apply first_of_domain (ys := ys15_8_372) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_310 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_310 : first 15 8 310 = true := by
  apply first_of_domain (ys := ys15_8_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_246 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 302, 300, 290, 288, 280, 274, 270, 260, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_246 : first 15 8 246 = true := by
  apply first_of_domain (ys := ys15_8_246) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_180 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 260, 250, 246, 230, 220, 218, 210, 204, 200, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_180 : first 15 8 180 = true := by
  apply first_of_domain (ys := ys15_8_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_120 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 320, 310, 302, 295, 290, 288, 280, 274, 270, 260, 250, 246, 230, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_120 : first 15 8 120 = true := by
  apply first_of_domain (ys := ys15_8_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_60 : List Nat := [414, 410, 400, 386, 380, 372, 370, 365, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 110, 106, 100, 92, 90, 85, 80, 78, 70, 64]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_60 : first 15 8 60 = true := by
  apply first_of_domain (ys := ys15_8_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
