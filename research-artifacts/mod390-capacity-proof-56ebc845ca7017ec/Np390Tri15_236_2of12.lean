import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_236_366 : List Nat := [380, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_366 : first 15 236 366 = true := by
  apply first_of_domain (ys := ys15_236_366) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_280 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_280 : first 15 236 280 = true := by
  apply first_of_domain (ys := ys15_236_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_180 : List Nat := [380, 370, 366, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 230, 220, 200, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_180 : first 15 236 180 = true := by
  apply first_of_domain (ys := ys15_236_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_100 : List Nat := [380, 370, 366, 360, 350, 340, 330, 314, 310, 300, 288, 280, 270, 262, 260, 250, 240, 230, 220, 210, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_100 : first 15 236 100 = true := by
  apply first_of_domain (ys := ys15_236_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_2 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 150, 140, 132, 130, 120, 110, 106, 100, 90, 70, 60, 54, 50, 40, 20, 10]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_2 : first 15 236 2 = true := by
  apply first_of_domain (ys := ys15_236_2) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
