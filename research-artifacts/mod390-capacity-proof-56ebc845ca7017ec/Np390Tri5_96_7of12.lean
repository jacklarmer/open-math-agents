import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_96_340 : List Nat := [382, 380, 370, 360, 356, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_340 : first 5 96 340 = true := by
  apply first_of_domain (ys := ys5_96_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_250 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_250 : first 5 96 250 = true := by
  apply first_of_domain (ys := ys5_96_250) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_160 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 226, 220, 210, 200, 190, 180, 174, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_160 : first 5 96 160 = true := by
  apply first_of_domain (ys := ys5_96_160) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_70 : List Nat := [382, 380, 370, 360, 356, 350, 340, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 130, 120, 110, 100, 90, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_70 : first 5 96 70 = true := by
  apply first_of_domain (ys := ys5_96_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
