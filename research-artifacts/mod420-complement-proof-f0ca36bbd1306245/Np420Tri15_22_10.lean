import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_22_358 : List Nat := [414, 410, 400, 390, 386, 372, 370, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_358 : first 15 22 358 = true := by
  apply first_of_domain (ys := ys15_22_358) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_290 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_290 : first 15 22 290 = true := by
  apply first_of_domain (ys := ys15_22_290) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_225 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 357, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 287, 280, 274, 270, 260, 250, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_225 : first 15 22 225 = true := by
  apply first_of_domain (ys := ys15_22_225) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_160 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 316, 310, 302, 300, 295, 288, 280, 274, 270, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_160 : first 15 22 160 = true := by
  apply first_of_domain (ys := ys15_22_160) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_92 : List Nat := [414, 410, 400, 390, 386, 370, 360, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 287, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 217, 210, 204, 200, 190, 180, 176, 170, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_92 : first 15 22 92 = true := by
  apply first_of_domain (ys := ys15_22_92) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_22_20 : List Nat := [414, 410, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 100, 92, 90, 85, 80, 78, 70, 64, 60, 50, 36]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_22_20 : first 15 22 20 = true := by
  apply first_of_domain (ys := ys15_22_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
