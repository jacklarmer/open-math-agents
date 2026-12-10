import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_366_350 : List Nat := [380, 370, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_350 : first 15 366 350 = true := by
  apply first_of_domain (ys := ys15_366_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_262 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_262 : first 15 366 262 = true := by
  apply first_of_domain (ys := ys15_366_262) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_180 : List Nat := [380, 370, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 236, 230, 220, 200, 190, 184]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_180 : first 15 366 180 = true := by
  apply first_of_domain (ys := ys15_366_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_100 : List Nat := [380, 370, 360, 350, 340, 330, 310, 300, 288, 280, 270, 262, 260, 250, 240, 236, 230, 220, 210, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_100 : first 15 366 100 = true := by
  apply first_of_domain (ys := ys15_366_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
