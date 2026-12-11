import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_78_370 : List Nat := [414, 410, 400, 390, 386, 380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_370 : first 15 78 370 = true := by
  apply first_of_domain (ys := ys15_78_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_302 : List Nat := [414, 410, 400, 390, 386, 370, 360, 358, 344, 340, 330, 320, 316, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_302 : first 15 78 302 = true := by
  apply first_of_domain (ys := ys15_78_302) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_240 : List Nat := [410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 280, 274, 270, 260, 250, 246]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_240 : first 15 78 240 = true := by
  apply first_of_domain (ys := ys15_78_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_176 : List Nat := [414, 410, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_176 : first 15 78 176 = true := by
  apply first_of_domain (ys := ys15_78_176) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_110 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 330, 320, 316, 302, 300, 290, 288, 280, 274, 270, 260, 250, 246, 240, 230, 225, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_110 : first 15 78 110 = true := by
  apply first_of_domain (ys := ys15_78_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_36 : List Nat := [410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 110, 106, 100, 92, 90, 85, 80, 70, 64, 60, 50, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_36 : first 15 78 36 = true := by
  apply first_of_domain (ys := ys15_78_36) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
