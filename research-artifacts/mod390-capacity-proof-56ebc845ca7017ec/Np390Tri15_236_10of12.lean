import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_236_310 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_310 : first 15 236 310 = true := by
  apply first_of_domain (ys := ys15_236_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_220 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_220 : first 15 236 220 = true := by
  apply first_of_domain (ys := ys15_236_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_130 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 140, 132]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_130 : first 15 236 130 = true := by
  apply first_of_domain (ys := ys15_236_130) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_40 : List Nat := [370, 366, 360, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 70, 60, 54, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_40 : first 15 236 40 = true := by
  apply first_of_domain (ys := ys15_236_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
