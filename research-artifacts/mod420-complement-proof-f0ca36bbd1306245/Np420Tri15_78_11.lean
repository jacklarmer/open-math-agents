import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys15_78_350 : List Nat := [414, 410, 400, 390, 386, 380, 370, 360, 358]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_350 : first 15 78 350 = true := by
  apply first_of_domain (ys := ys15_78_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_288 : List Nat := [414, 413, 410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 343, 340, 330, 320, 316, 310, 302, 300, 295, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_288 : first 15 78 288 = true := by
  apply first_of_domain (ys := ys15_78_288) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_220 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_220 : first 15 78 220 = true := by
  apply first_of_domain (ys := ys15_78_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_155 : List Nat := [414, 413, 410, 400, 390, 386, 380, 370, 365, 360, 350, 344, 340, 330, 320, 316, 302, 300, 290, 288, 274, 273, 270, 260, 246, 240, 230, 225, 220, 210, 204, 200, 190, 180, 176, 162, 160]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_155 : first 15 78 155 = true := by
  apply first_of_domain (ys := ys15_78_155) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_90 : List Nat := [414, 410, 400, 390, 386, 380, 370, 365, 358, 350, 344, 340, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 200, 190, 176, 170, 162, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 100, 92]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_90 : first 15 78 90 = true := by
  apply first_of_domain (ys := ys15_78_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_78_8 : List Nat := [414, 410, 400, 390, 386, 370, 360, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 273, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 203, 200, 190, 180, 176, 170, 162, 160, 155, 150, 140, 134, 130, 120, 110, 106, 92, 90, 80, 64, 60, 50, 40, 36, 20, 10]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_78_8 : first 15 78 8 = true := by
  apply first_of_domain (ys := ys15_78_8) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
