import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_106_350 : List Nat := [380, 370, 366, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_350 : first 15 106 350 = true := by
  apply first_of_domain (ys := ys15_106_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_260 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 270, 262]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_260 : first 15 106 260 = true := by
  apply first_of_domain (ys := ys15_106_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_170 : List Nat := [380, 370, 366, 360, 350, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 240, 236, 230, 210, 200, 190, 184, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_170 : first 15 106 170 = true := by
  apply first_of_domain (ys := ys15_106_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_80 : List Nat := [380, 370, 366, 360, 350, 330, 320, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 158, 150, 140, 130, 120, 110, 100, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_80 : first 15 106 80 = true := by
  apply first_of_domain (ys := ys15_106_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
