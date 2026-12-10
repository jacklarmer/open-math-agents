import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_236_320 : List Nat := [380, 370, 366, 360, 350, 340, 330]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_320 : first 15 236 320 = true := by
  apply first_of_domain (ys := ys15_236_320) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_240 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_240 : first 15 236 240 = true := by
  apply first_of_domain (ys := ys15_236_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_140 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 275, 270, 262, 260, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_140 : first 15 236 140 = true := by
  apply first_of_domain (ys := ys15_236_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_54 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 288, 280, 270, 250, 240, 230, 220, 210, 200, 190, 180, 170, 158, 150, 140, 132, 120, 110, 106, 90, 80, 70, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_54 : first 15 236 54 = true := by
  apply first_of_domain (ys := ys15_236_54) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
