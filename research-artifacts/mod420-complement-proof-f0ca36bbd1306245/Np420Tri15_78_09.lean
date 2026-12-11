import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_78_360 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_360 : first 15 78 360 = true := by
  apply first_of_domain (ys := ys15_78_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_295 : List Nat := [414, 413, 410, 400, 390, 386, 380, 370, 365, 360, 350, 340, 330, 320, 316, 302, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_295 : first 15 78 295 = true := by
  apply first_of_domain (ys := ys15_78_295) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_230 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_230 : first 15 78 230 = true := by
  apply first_of_domain (ys := ys15_78_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_162 : List Nat := [410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 280, 274, 270, 260, 250, 232, 230, 220, 218, 204, 200, 190, 176, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_162 : first 15 78 162 = true := by
  apply first_of_domain (ys := ys15_78_162) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_100 : List Nat := [414, 410, 400, 390, 386, 380, 370, 360, 358, 344, 340, 330, 316, 310, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 190, 180, 176, 170, 162, 160, 155, 150, 140, 130, 120, 110, 106]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_100 : first 15 78 100 = true := by
  apply first_of_domain (ys := ys15_78_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_20 : List Nat := [414, 410, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 100, 92, 90, 85, 80, 70, 64, 60, 50, 36, 22]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_20 : first 15 78 20 = true := by
  apply first_of_domain (ys := ys15_78_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
