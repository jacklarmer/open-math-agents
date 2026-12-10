import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_366_380 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_380 : first 15 366 380 = true := by
  apply first_of_domain (ys := ys15_366_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_280 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_280 : first 15 366 280 = true := by
  apply first_of_domain (ys := ys15_366_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_200 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_200 : first 15 366 200 = true := by
  apply first_of_domain (ys := ys15_366_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_120 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 290, 288, 280, 275, 262, 260, 250, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_120 : first 15 366 120 = true := by
  apply first_of_domain (ys := ys15_366_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_20 : List Nat := [380, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 80, 70, 60, 50, 28]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_20 : first 15 366 20 = true := by
  apply first_of_domain (ys := ys15_366_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
