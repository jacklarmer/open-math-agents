import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_36_360 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_360 : first 15 36 360 = true := by
  apply first_of_domain (ys := ys15_36_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_295 : List Nat := [410, 400, 390, 386, 380, 372, 371, 370, 365, 360, 358, 350, 344, 340, 330, 320, 302, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_295 : first 15 36 295 = true := by
  apply first_of_domain (ys := ys15_36_295) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_230 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_230 : first 15 36 230 = true := by
  apply first_of_domain (ys := ys15_36_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_161 : List Nat := [386, 371, 365, 350, 246, 231, 225, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_161 : first 15 36 161 = true := by
  apply first_of_domain (ys := ys15_36_161) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_92 : List Nat := [410, 390, 386, 380, 372, 370, 365, 360, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 232, 230, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 140, 134, 130, 120, 110, 106, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_92 : first 15 36 92 = true := by
  apply first_of_domain (ys := ys15_36_92) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_20 : List Nat := [410, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 100, 92, 90, 85, 80, 78, 70, 64, 60, 50, 22]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_20 : first 15 36 20 = true := by
  apply first_of_domain (ys := ys15_36_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
