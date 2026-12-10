import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_366_288 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_288 : first 15 366 288 = true := by
  apply first_of_domain (ys := ys15_366_288) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_210 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_210 : first 15 366 210 = true := by
  apply first_of_domain (ys := ys15_366_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_130 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 140, 132]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_130 : first 15 366 130 = true := by
  apply first_of_domain (ys := ys15_366_130) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_28 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 70, 60, 50, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_28 : first 15 366 28 = true := by
  apply first_of_domain (ys := ys15_366_28) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
