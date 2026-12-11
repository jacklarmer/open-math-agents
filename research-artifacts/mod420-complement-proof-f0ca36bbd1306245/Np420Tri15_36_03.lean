import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_36_386 : List Nat := [410, 400, 390]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_386 : first 15 36 386 = true := by
  apply first_of_domain (ys := ys15_36_386) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_320 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_320 : first 15 36 320 = true := by
  apply first_of_domain (ys := ys15_36_320) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_260 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_260 : first 15 36 260 = true := by
  apply first_of_domain (ys := ys15_36_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_200 : List Nat := [410, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 246, 240, 232, 230, 225, 218, 210, 204]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_200 : first 15 36 200 = true := by
  apply first_of_domain (ys := ys15_36_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_134 : List Nat := [410, 400, 390, 386, 380, 372, 370, 365, 360, 350, 344, 340, 330, 320, 302, 300, 290, 288, 274, 270, 260, 246, 240, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 162, 160, 150, 148]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_134 : first 15 36 134 = true := by
  apply first_of_domain (ys := ys15_36_134) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_36_70 : List Nat := [410, 400, 390, 372, 370, 360, 358, 340, 330, 320, 316, 310, 302, 301, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 231, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 134, 130, 120, 110, 100, 92, 90, 80, 78]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_36_70 : first 15 36 70 = true := by
  apply first_of_domain (ys := ys15_36_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
