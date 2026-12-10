import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_106_340 : List Nat := [380, 370, 366, 360, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_340 : first 15 106 340 = true := by
  apply first_of_domain (ys := ys15_106_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_250 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_250 : first 15 106 250 = true := by
  apply first_of_domain (ys := ys15_106_250) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_160 : List Nat := [380, 370, 360, 350, 340, 330, 310, 300, 290, 288, 280, 270, 262, 250, 240, 220, 210, 200, 190, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_160 : first 15 106 160 = true := by
  apply first_of_domain (ys := ys15_106_160) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_70 : List Nat := [380, 370, 366, 360, 340, 330, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 132, 130, 120, 110, 100, 90, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_70 : first 15 106 70 = true := by
  apply first_of_domain (ys := ys15_106_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
