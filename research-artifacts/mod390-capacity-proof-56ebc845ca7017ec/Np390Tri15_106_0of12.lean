import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_106_380 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_380 : first 15 106 380 = true := by
  apply first_of_domain (ys := ys15_106_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_288 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_288 : first 15 106 288 = true := by
  apply first_of_domain (ys := ys15_106_288) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_210 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_210 : first 15 106 210 = true := by
  apply first_of_domain (ys := ys15_106_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_130 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 140, 132]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_130 : first 15 106 130 = true := by
  apply first_of_domain (ys := ys15_106_130) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_20 : List Nat := [380, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 100, 90, 80, 70, 60, 54, 50, 28]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_20 : first 15 106 20 = true := by
  apply first_of_domain (ys := ys15_106_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
