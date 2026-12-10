import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_106_366 : List Nat := [380, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_366 : first 15 106 366 = true := by
  apply first_of_domain (ys := ys15_106_366) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_275 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_275 : first 15 106 275 = true := by
  apply first_of_domain (ys := ys15_106_275) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_190 : List Nat := [370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 220, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_190 : first 15 106 190 = true := by
  apply first_of_domain (ys := ys15_106_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_110 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 300, 290, 288, 275, 270, 262, 260, 250, 240, 236, 230, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_110 : first 15 106 110 = true := by
  apply first_of_domain (ys := ys15_106_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_2 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 280, 270, 262, 260, 250, 240, 236, 230, 220, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 100, 90, 80, 70, 60, 54, 50, 40, 20, 10]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_106_2 : first 15 106 2 = true := by
  apply first_of_domain (ys := ys15_106_2) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
