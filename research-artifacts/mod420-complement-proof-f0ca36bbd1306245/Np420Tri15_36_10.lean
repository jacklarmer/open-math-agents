import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_36_358 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_358 : first 15 36 358 = true := by
  apply first_of_domain (ys := ys15_36_358) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_290 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_290 : first 15 36 290 = true := by
  apply first_of_domain (ys := ys15_36_290) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_225 : List Nat := [410, 400, 390, 386, 380, 372, 371, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 301, 300, 295, 290, 280, 274, 270, 260, 250, 232, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_225 : first 15 36 225 = true := by
  apply first_of_domain (ys := ys15_36_225) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_160 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 316, 310, 302, 300, 295, 288, 280, 274, 270, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_160 : first 15 36 160 = true := by
  apply first_of_domain (ys := ys15_36_160) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_91 : List Nat := [371, 316, 301, 295, 280, 246, 231, 225, 210, 176, 155, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_91 : first 15 36 91 = true := by
  apply first_of_domain (ys := ys15_36_91) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_10 : List Nat := [400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 100, 92, 90, 85, 80, 78, 70, 64, 60, 50, 40, 22]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_10 : first 15 36 10 = true := by
  apply first_of_domain (ys := ys15_36_10) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
