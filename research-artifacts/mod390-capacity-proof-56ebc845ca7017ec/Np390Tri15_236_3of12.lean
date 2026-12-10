import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_236_360 : List Nat := [380, 370, 366]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_360 : first 15 236 360 = true := by
  apply first_of_domain (ys := ys15_236_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_275 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_275 : first 15 236 275 = true := by
  apply first_of_domain (ys := ys15_236_275) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_170 : List Nat := [380, 370, 366, 360, 350, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 240, 230, 210, 200, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_170 : first 15 236 170 = true := by
  apply first_of_domain (ys := ys15_236_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_91 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_91 : first 15 236 91 = true := by
  apply first_of_domain (ys := ys15_236_91) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
