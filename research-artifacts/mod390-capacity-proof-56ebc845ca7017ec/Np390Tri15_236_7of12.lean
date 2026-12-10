import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_236_330 : List Nat := [380, 370, 366, 360, 350, 340]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_330 : first 15 236 330 = true := by
  apply first_of_domain (ys := ys15_236_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_250 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_250 : first 15 236 250 = true := by
  apply first_of_domain (ys := ys15_236_250) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_145 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 220, 210, 200, 190, 180, 170, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_145 : first 15 236 145 = true := by
  apply first_of_domain (ys := ys15_236_145) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_60 : List Nat := [380, 370, 366, 350, 340, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 110, 106, 100, 90, 80, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_60 : first 15 236 60 = true := by
  apply first_of_domain (ys := ys15_236_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
