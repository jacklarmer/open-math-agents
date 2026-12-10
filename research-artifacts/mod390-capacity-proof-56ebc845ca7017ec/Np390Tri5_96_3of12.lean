import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_96_360 : List Nat := [382, 380, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_360 : first 5 96 360 = true := by
  apply first_of_domain (ys := ys5_96_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_270 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_270 : first 5 96 270 = true := by
  apply first_of_domain (ys := ys5_96_270) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_190 : List Nat := [382, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_190 : first 5 96 190 = true := by
  apply first_of_domain (ys := ys5_96_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_110 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 278, 270, 265, 260, 252, 250, 240, 230, 226, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_110 : first 5 96 110 = true := by
  apply first_of_domain (ys := ys5_96_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
