import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_106_370 : List Nat := [380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_370 : first 15 106 370 = true := by
  apply first_of_domain (ys := ys15_106_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_280 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_280 : first 15 106 280 = true := by
  apply first_of_domain (ys := ys15_106_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_200 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_200 : first 15 106 200 = true := by
  apply first_of_domain (ys := ys15_106_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_120 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 290, 288, 280, 275, 262, 260, 250, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_120 : first 15 106 120 = true := by
  apply first_of_domain (ys := ys15_106_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_10 : List Nat := [370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 100, 90, 80, 70, 60, 54, 50, 40, 28]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_10 : first 15 106 10 = true := by
  apply first_of_domain (ys := ys15_106_10) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
