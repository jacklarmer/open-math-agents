import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_366_300 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_300 : first 15 366 300 = true := by
  apply first_of_domain (ys := ys15_366_300) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_221 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_221 : first 15 366 221 = true := by
  apply first_of_domain (ys := ys15_366_221) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_140 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 275, 270, 262, 260, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_140 : first 15 366 140 = true := by
  apply first_of_domain (ys := ys15_366_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_50 : List Nat := [380, 360, 350, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 90, 80, 70, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_50 : first 15 366 50 = true := by
  apply first_of_domain (ys := ys15_366_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
