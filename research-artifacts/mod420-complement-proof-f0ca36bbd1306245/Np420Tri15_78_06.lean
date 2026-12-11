import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_78_380 : List Nat := [414, 410, 400, 390, 386]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_380 : first 15 78 380 = true := by
  apply first_of_domain (ys := ys15_78_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_310 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 360, 350, 340, 330, 320, 316]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_310 : first 15 78 310 = true := by
  apply first_of_domain (ys := ys15_78_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_246 : List Nat := [410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_246 : first 15 78 246 = true := by
  apply first_of_domain (ys := ys15_78_246) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_180 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 260, 250, 246, 232, 230, 220, 218, 210, 204, 200, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_180 : first 15 78 180 = true := by
  apply first_of_domain (ys := ys15_78_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_120 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 320, 316, 310, 302, 295, 290, 288, 280, 274, 270, 260, 250, 246, 232, 230, 220, 218, 210, 204, 200, 190, 180, 176, 170, 160, 155, 150, 148, 140, 134, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_120 : first 15 78 120 = true := by
  apply first_of_domain (ys := ys15_78_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_40 : List Nat := [414, 400, 390, 386, 370, 360, 358, 350, 344, 340, 330, 320, 316, 310, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 100, 92, 90, 85, 70, 64, 60, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_40 : first 15 78 40 = true := by
  apply first_of_domain (ys := ys15_78_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
