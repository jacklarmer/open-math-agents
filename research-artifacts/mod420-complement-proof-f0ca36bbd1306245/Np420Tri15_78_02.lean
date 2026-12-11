import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_78_410 : List Nat := [414]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_410 : first 15 78 410 = true := by
  apply first_of_domain (ys := ys15_78_410) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_340 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_340 : first 15 78 340 = true := by
  apply first_of_domain (ys := ys15_78_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_273 : List Nat := [413, 365, 358, 350, 343, 295, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_273 : first 15 78 273 = true := by
  apply first_of_domain (ys := ys15_78_273) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_204 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 240, 232, 230, 225, 220, 218, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_204 : first 15 78 204 = true := by
  apply first_of_domain (ys := ys15_78_204) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_140 : List Nat := [414, 413, 410, 400, 390, 386, 380, 370, 365, 360, 350, 344, 340, 330, 320, 316, 302, 300, 290, 288, 274, 273, 270, 260, 250, 246, 240, 230, 225, 220, 210, 204, 200, 190, 180, 176, 170, 162, 160, 150, 148]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_140 : first 15 78 140 = true := by
  apply first_of_domain (ys := ys15_78_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_70 : List Nat := [414, 410, 400, 390, 386, 370, 360, 358, 344, 343, 340, 330, 320, 316, 310, 300, 295, 290, 288, 280, 274, 273, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 134, 130, 120, 110, 106, 100, 92, 90, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_70 : first 15 78 70 = true := by
  apply first_of_domain (ys := ys15_78_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
