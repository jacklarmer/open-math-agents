import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_366_290 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_290 : first 15 366 290 = true := by
  apply first_of_domain (ys := ys15_366_290) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_220 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_220 : first 15 366 220 = true := by
  apply first_of_domain (ys := ys15_366_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_132 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_132 : first 15 366 132 = true := by
  apply first_of_domain (ys := ys15_366_132) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_40 : List Nat := [370, 360, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 70, 60, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_40 : first 15 366 40 = true := by
  apply first_of_domain (ys := ys15_366_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
