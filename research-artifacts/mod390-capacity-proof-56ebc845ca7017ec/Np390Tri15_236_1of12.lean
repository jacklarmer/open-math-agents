import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_236_370 : List Nat := [380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_370 : first 15 236 370 = true := by
  apply first_of_domain (ys := ys15_236_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_288 : List Nat := [380, 370, 366, 360, 350, 330, 320, 314, 310, 300, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_288 : first 15 236 288 = true := by
  apply first_of_domain (ys := ys15_236_288) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_190 : List Nat := [370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 220, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_190 : first 15 236 190 = true := by
  apply first_of_domain (ys := ys15_236_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_106 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 230, 220, 210, 200, 190, 180, 170, 158, 150, 140, 132, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_106 : first 15 236 106 = true := by
  apply first_of_domain (ys := ys15_236_106) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_10 : List Nat := [370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 80, 70, 60, 54, 50, 40, 28]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_10 : first 15 236 10 = true := by
  apply first_of_domain (ys := ys15_236_10) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
