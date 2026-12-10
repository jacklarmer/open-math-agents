import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_366_314 : List Nat := [380, 370, 360, 350, 340, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_314 : first 15 366 314 = true := by
  apply first_of_domain (ys := ys15_366_314) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_236 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 288, 280, 270, 262, 250, 240]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_236 : first 15 366 236 = true := by
  apply first_of_domain (ys := ys15_366_236) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_150 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 290, 288, 280, 275, 262, 260, 250, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_150 : first 15 366 150 = true := by
  apply first_of_domain (ys := ys15_366_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_70 : List Nat := [380, 370, 360, 340, 330, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 132, 130, 120, 110, 106, 100, 90, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_366_70 : first 15 366 70 = true := by
  apply first_of_domain (ys := ys15_366_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
