import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_236_380 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_380 : first 15 236 380 = true := by
  apply first_of_domain (ys := ys15_236_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_290 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_290 : first 15 236 290 = true := by
  apply first_of_domain (ys := ys15_236_290) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_200 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_200 : first 15 236 200 = true := by
  apply first_of_domain (ys := ys15_236_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_110 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 300, 290, 288, 275, 270, 262, 260, 250, 240, 230, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_110 : first 15 236 110 = true := by
  apply first_of_domain (ys := ys15_236_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_20 : List Nat := [380, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 80, 70, 60, 54, 50, 28]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_20 : first 15 236 20 = true := by
  apply first_of_domain (ys := ys15_236_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
