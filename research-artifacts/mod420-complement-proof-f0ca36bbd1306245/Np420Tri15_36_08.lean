import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_36_365 : List Nat := [410, 400, 390, 372, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_365 : first 15 36 365 = true := by
  apply first_of_domain (ys := ys15_36_365) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_300 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_300 : first 15 36 300 = true := by
  apply first_of_domain (ys := ys15_36_300) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_231 : List Nat := [386, 371, 365, 350, 316, 301, 295, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_231 : first 15 36 231 = true := by
  apply first_of_domain (ys := ys15_36_231) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_162 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 320, 316, 310, 302, 300, 295, 290, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_162 : first 15 36 162 = true := by
  apply first_of_domain (ys := ys15_36_162) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_100 : List Nat := [410, 400, 390, 380, 372, 370, 360, 358, 340, 330, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_100 : first 15 36 100 = true := by
  apply first_of_domain (ys := ys15_36_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_22 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 100, 92, 90, 85, 80, 78, 70, 64, 60, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_22 : first 15 36 22 = true := by
  apply first_of_domain (ys := ys15_36_22) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
