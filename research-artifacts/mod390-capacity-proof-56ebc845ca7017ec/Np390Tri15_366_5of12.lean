import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_366_330 : List Nat := [380, 370, 360, 350, 340]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_330 : first 15 366 330 = true := by
  apply first_of_domain (ys := ys15_366_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_250 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_250 : first 15 366 250 = true := by
  apply first_of_domain (ys := ys15_366_250) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_160 : List Nat := [380, 370, 360, 350, 340, 330, 310, 300, 290, 288, 280, 270, 262, 250, 240, 220, 210, 200, 190, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_160 : first 15 366 160 = true := by
  apply first_of_domain (ys := ys15_366_160) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_90 : List Nat := [380, 370, 360, 350, 340, 320, 314, 310, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_90 : first 15 366 90 = true := by
  apply first_of_domain (ys := ys15_366_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
