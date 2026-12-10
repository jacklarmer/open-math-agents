import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_96_370 : List Nat := [382, 380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_370 : first 5 96 370 = true := by
  apply first_of_domain (ys := ys5_96_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_278 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_278 : first 5 96 278 = true := by
  apply first_of_domain (ys := ys5_96_278) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_200 : List Nat := [380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_200 : first 5 96 200 = true := by
  apply first_of_domain (ys := ys5_96_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_120 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 278, 260, 252, 250, 230, 226, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_120 : first 5 96 120 = true := by
  apply first_of_domain (ys := ys5_96_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_18 : List Nat := [380, 370, 360, 356, 350, 340, 320, 310, 300, 290, 280, 278, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 90, 80, 70, 60, 50, 44, 40, 30, 20]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_18 : first 5 96 18 = true := by
  apply first_of_domain (ys := ys5_96_18) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
