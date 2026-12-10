import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_96_350 : List Nat := [382, 380, 370, 360, 356]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_350 : first 5 96 350 = true := by
  apply first_of_domain (ys := ys5_96_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_252 : List Nat := [382, 380, 370, 360, 356, 350, 340, 320, 310, 300, 290, 280, 278, 260]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_252 : first 5 96 252 = true := by
  apply first_of_domain (ys := ys5_96_252) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_170 : List Nat := [382, 380, 370, 360, 356, 350, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 226, 210, 200, 190, 180, 174]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_170 : first 5 96 170 = true := by
  apply first_of_domain (ys := ys5_96_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_80 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 150, 148, 140, 135, 130, 122, 120, 110, 100, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_80 : first 5 96 80 = true := by
  apply first_of_domain (ys := ys5_96_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
