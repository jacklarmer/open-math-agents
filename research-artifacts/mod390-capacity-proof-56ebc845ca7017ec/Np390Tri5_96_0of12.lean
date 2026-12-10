import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_96_382 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_382 : first 5 96 382 = true := by
  apply first_of_domain (ys := ys5_96_382) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_290 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_290 : first 5 96 290 = true := by
  apply first_of_domain (ys := ys5_96_290) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_220 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 260, 252, 250, 240, 230, 226]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_220 : first 5 96 220 = true := by
  apply first_of_domain (ys := ys5_96_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_130 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_130 : first 5 96 130 = true := by
  apply first_of_domain (ys := ys5_96_130) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_30 : List Nat := [382, 380, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 90, 80, 70, 50, 44, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_30 : first 5 96 30 = true := by
  apply first_of_domain (ys := ys5_96_30) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
