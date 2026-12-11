import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_78_358 : List Nat := [414, 413, 410, 400, 390, 386, 380, 370, 365, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_358 : first 15 78 358 = true := by
  apply first_of_domain (ys := ys15_78_358) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_290 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_290 : first 15 78 290 = true := by
  apply first_of_domain (ys := ys15_78_290) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_225 : List Nat := [413, 410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 343, 340, 330, 320, 316, 310, 302, 300, 295, 290, 280, 274, 270, 260, 250, 246, 232, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_225 : first 15 78 225 = true := by
  apply first_of_domain (ys := ys15_78_225) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_160 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 330, 316, 310, 302, 300, 295, 288, 280, 274, 270, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_160 : first 15 78 160 = true := by
  apply first_of_domain (ys := ys15_78_160) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_92 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 360, 350, 344, 340, 330, 320, 316, 302, 300, 290, 288, 274, 270, 260, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 162, 160, 150, 148, 134, 130, 120, 110, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_92 : first 15 78 92 = true := by
  apply first_of_domain (ys := ys15_78_92) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_10 : List Nat := [414, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 100, 92, 90, 85, 80, 70, 64, 60, 50, 40, 36, 22]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_10 : first 15 78 10 = true := by
  apply first_of_domain (ys := ys15_78_10) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
