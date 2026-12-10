import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_236_350 : List Nat := [380, 370, 366, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_350 : first 15 236 350 = true := by
  apply first_of_domain (ys := ys15_236_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_262 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 280, 275, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_262 : first 15 236 262 = true := by
  apply first_of_domain (ys := ys15_236_262) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_158 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_158 : first 15 236 158 = true := by
  apply first_of_domain (ys := ys15_236_158) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_80 : List Nat := [380, 370, 366, 360, 350, 330, 320, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 158, 150, 140, 132, 130, 120, 110, 106, 100, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_80 : first 15 236 80 = true := by
  apply first_of_domain (ys := ys15_236_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
