import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_366_340 : List Nat := [380, 370, 360, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_340 : first 15 366 340 = true := by
  apply first_of_domain (ys := ys15_366_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_260 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 270, 262]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_260 : first 15 366 260 = true := by
  apply first_of_domain (ys := ys15_366_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_170 : List Nat := [380, 370, 360, 350, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 240, 236, 230, 210, 200, 190, 184, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_170 : first 15 366 170 = true := by
  apply first_of_domain (ys := ys15_366_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_91 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_91 : first 15 366 91 = true := by
  apply first_of_domain (ys := ys15_366_91) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
