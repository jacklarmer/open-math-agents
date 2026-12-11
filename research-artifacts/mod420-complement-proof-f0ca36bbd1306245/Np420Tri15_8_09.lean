import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_8_360 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_360 : first 15 8 360 = true := by
  apply first_of_domain (ys := ys15_8_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_295 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 343, 340, 330, 320, 316, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_295 : first 15 8 295 = true := by
  apply first_of_domain (ys := ys15_8_295) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_230 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_230 : first 15 8 230 = true := by
  apply first_of_domain (ys := ys15_8_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_162 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 302, 300, 290, 270, 260, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_162 : first 15 8 162 = true := by
  apply first_of_domain (ys := ys15_8_162) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_100 : List Nat := [414, 410, 400, 390, 386, 380, 370, 360, 340, 330, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_100 : first 15 8 100 = true := by
  apply first_of_domain (ys := ys15_8_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_8_36 : List Nat := [410, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 92, 90, 80, 78, 70, 60, 50, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_8_36 : first 15 8 36 = true := by
  apply first_of_domain (ys := ys15_8_36) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
