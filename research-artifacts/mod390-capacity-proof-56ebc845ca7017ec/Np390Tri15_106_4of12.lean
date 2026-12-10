import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_106_351 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_351 : first 15 106 351 = true := by
  apply first_of_domain (ys := ys15_106_351) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_262 : List Nat := [380, 370, 366, 360, 350, 330, 320, 310, 300, 288, 280, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_262 : first 15 106 262 = true := by
  apply first_of_domain (ys := ys15_106_262) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_180 : List Nat := [380, 370, 366, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 236, 230, 220, 200, 190, 184]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_180 : first 15 106 180 = true := by
  apply first_of_domain (ys := ys15_106_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_90 : List Nat := [380, 370, 366, 360, 350, 340, 320, 310, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_90 : first 15 106 90 = true := by
  apply first_of_domain (ys := ys15_106_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
