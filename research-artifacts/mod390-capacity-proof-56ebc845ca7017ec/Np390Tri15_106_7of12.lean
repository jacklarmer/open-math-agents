import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_106_330 : List Nat := [380, 370, 366, 360, 350, 340]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_330 : first 15 106 330 = true := by
  apply first_of_domain (ys := ys15_106_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_240 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_240 : first 15 106 240 = true := by
  apply first_of_domain (ys := ys15_106_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_158 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 260, 250, 240, 236, 230, 220, 200, 190, 184, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_158 : first 15 106 158 = true := by
  apply first_of_domain (ys := ys15_106_158) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_60 : List Nat := [380, 370, 366, 350, 340, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 110, 100, 90, 80, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_60 : first 15 106 60 = true := by
  apply first_of_domain (ys := ys15_106_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
