import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_8_390 : List Nat := [414, 410, 400]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_390 : first 15 8 390 = true := by
  apply first_of_domain (ys := ys15_8_390) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_330 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_330 : first 15 8 330 = true := by
  apply first_of_domain (ys := ys15_8_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_270 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_270 : first 15 8 270 = true := by
  apply first_of_domain (ys := ys15_8_270) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_203 : List Nat := [365, 358, 350, 343, 295, 288, 280, 273]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_203 : first 15 8 203 = true := by
  apply first_of_domain (ys := ys15_8_203) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_134 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 300, 290, 288, 280, 274, 270, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_134 : first 15 8 134 = true := by
  apply first_of_domain (ys := ys15_8_134) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_70 : List Nat := [414, 410, 400, 390, 386, 370, 360, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 273, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 203, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 134, 130, 120, 110, 106, 100, 90, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_70 : first 15 8 70 = true := by
  apply first_of_domain (ys := ys15_8_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
