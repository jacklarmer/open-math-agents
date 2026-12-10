import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_366_360 : List Nat := [380, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_360 : first 15 366 360 = true := by
  apply first_of_domain (ys := ys15_366_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_270 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_270 : first 15 366 270 = true := by
  apply first_of_domain (ys := ys15_366_270) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_184 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 288, 280, 270, 262, 250, 240, 220, 210, 200, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_184 : first 15 366 184 = true := by
  apply first_of_domain (ys := ys15_366_184) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_106 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 230, 220, 210, 200, 190, 184, 180, 170, 158, 150, 140, 132, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_106 : first 15 366 106 = true := by
  apply first_of_domain (ys := ys15_366_106) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_2 : List Nat := [380, 370, 360, 350, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 80, 70, 60, 50, 40, 20, 10]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_2 : first 15 366 2 = true := by
  apply first_of_domain (ys := ys15_366_2) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
