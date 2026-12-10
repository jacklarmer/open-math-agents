import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_106_360 : List Nat := [380, 370, 366]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_360 : first 15 106 360 = true := by
  apply first_of_domain (ys := ys15_106_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_270 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_270 : first 15 106 270 = true := by
  apply first_of_domain (ys := ys15_106_270) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_184 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 250, 240, 230, 220, 210, 200, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_184 : first 15 106 184 = true := by
  apply first_of_domain (ys := ys15_106_184) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_100 : List Nat := [380, 370, 366, 360, 350, 340, 330, 310, 300, 288, 280, 270, 262, 260, 250, 240, 236, 230, 220, 210, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_100 : first 15 106 100 = true := by
  apply first_of_domain (ys := ys15_106_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
