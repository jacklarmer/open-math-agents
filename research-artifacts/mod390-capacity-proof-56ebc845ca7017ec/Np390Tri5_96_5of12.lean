import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_96_351 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_351 : first 5 96 351 = true := by
  apply first_of_domain (ys := ys5_96_351) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_260 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_260 : first 5 96 260 = true := by
  apply first_of_domain (ys := ys5_96_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_174 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 250, 240, 230, 220, 210, 200, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_174 : first 5 96 174 = true := by
  apply first_of_domain (ys := ys5_96_174) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_90 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 290, 280, 278, 270, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_90 : first 5 96 90 = true := by
  apply first_of_domain (ys := ys5_96_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
