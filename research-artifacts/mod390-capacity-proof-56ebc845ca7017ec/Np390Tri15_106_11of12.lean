import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_106_290 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_290 : first 15 106 290 = true := by
  apply first_of_domain (ys := ys15_106_290) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_220 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_220 : first 15 106 220 = true := by
  apply first_of_domain (ys := ys15_106_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_132 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 280, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 150, 145, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_132 : first 15 106 132 = true := by
  apply first_of_domain (ys := ys15_106_132) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_28 : List Nat := [380, 370, 366, 360, 350, 330, 320, 310, 300, 288, 280, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 100, 90, 80, 70, 60, 54, 50, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_28 : first 15 106 28 = true := by
  apply first_of_domain (ys := ys15_106_28) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
