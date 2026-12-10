import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_106_320 : List Nat := [380, 370, 366, 360, 350, 340, 330]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_320 : first 15 106 320 = true := by
  apply first_of_domain (ys := ys15_106_320) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_236 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_236 : first 15 106 236 = true := by
  apply first_of_domain (ys := ys15_106_236) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_150 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 290, 288, 280, 275, 262, 260, 250, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_150 : first 15 106 150 = true := by
  apply first_of_domain (ys := ys15_106_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_54 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 236, 220, 210, 200, 190, 184, 180, 170, 150, 140, 132, 120, 110, 100, 90, 80, 70, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_54 : first 15 106 54 = true := by
  apply first_of_domain (ys := ys15_106_54) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
