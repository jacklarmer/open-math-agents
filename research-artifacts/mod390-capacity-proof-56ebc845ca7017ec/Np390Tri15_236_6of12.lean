import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_236_340 : List Nat := [380, 370, 366, 360, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_340 : first 15 236 340 = true := by
  apply first_of_domain (ys := ys15_236_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_260 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 270, 262]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_260 : first 15 236 260 = true := by
  apply first_of_domain (ys := ys15_236_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_150 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 290, 288, 280, 275, 262, 260, 250, 230, 220, 210, 200, 190, 180, 170, 160, 158]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_150 : first 15 236 150 = true := by
  apply first_of_domain (ys := ys15_236_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_70 : List Nat := [380, 370, 366, 360, 340, 330, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 132, 130, 120, 110, 106, 100, 90, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_70 : first 15 236 70 = true := by
  apply first_of_domain (ys := ys15_236_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
