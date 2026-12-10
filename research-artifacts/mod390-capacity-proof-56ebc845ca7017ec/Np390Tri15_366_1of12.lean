import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_366_370 : List Nat := [380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_370 : first 15 366 370 = true := by
  apply first_of_domain (ys := ys15_366_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_275 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_275 : first 15 366 275 = true := by
  apply first_of_domain (ys := ys15_366_275) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_190 : List Nat := [370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 220, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_190 : first 15 366 190 = true := by
  apply first_of_domain (ys := ys15_366_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_110 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 300, 290, 288, 275, 270, 262, 260, 250, 240, 236, 230, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_110 : first 15 366 110 = true := by
  apply first_of_domain (ys := ys15_366_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_10 : List Nat := [370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 80, 70, 60, 50, 40, 28]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_10 : first 15 366 10 = true := by
  apply first_of_domain (ys := ys15_366_10) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
