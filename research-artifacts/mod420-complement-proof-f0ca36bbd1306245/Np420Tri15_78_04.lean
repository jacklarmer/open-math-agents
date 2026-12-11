import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_78_390 : List Nat := [414, 410, 400]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_390 : first 15 78 390 = true := by
  apply first_of_domain (ys := ys15_78_390) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_320 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 330]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_320 : first 15 78 320 = true := by
  apply first_of_domain (ys := ys15_78_320) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_260 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 330, 320, 310, 302, 300, 295, 290, 288, 280, 274, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_260 : first 15 78 260 = true := by
  apply first_of_domain (ys := ys15_78_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_200 : List Nat := [414, 410, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 246, 240, 232, 230, 225, 218, 210, 204]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_200 : first 15 78 200 = true := by
  apply first_of_domain (ys := ys15_78_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_133 : List Nat := [413, 358, 343, 295, 288, 280, 273, 225, 218, 210, 155, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_133 : first 15 78 133 = true := by
  apply first_of_domain (ys := ys15_78_133) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_60 : List Nat := [414, 410, 400, 386, 380, 370, 365, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 110, 106, 100, 92, 90, 85, 80, 70, 64]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_60 : first 15 78 60 = true := by
  apply first_of_domain (ys := ys15_78_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
