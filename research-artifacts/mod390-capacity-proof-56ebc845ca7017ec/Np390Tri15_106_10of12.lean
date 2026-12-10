import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_106_300 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_300 : first 15 106 300 = true := by
  apply first_of_domain (ys := ys15_106_300) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_221 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_221 : first 15 106 221 = true := by
  apply first_of_domain (ys := ys15_106_221) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_140 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 275, 270, 262, 260, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_140 : first 15 106 140 = true := by
  apply first_of_domain (ys := ys15_106_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_40 : List Nat := [370, 366, 360, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 100, 90, 70, 60, 54, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_40 : first 15 106 40 = true := by
  apply first_of_domain (ys := ys15_106_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
