import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_96_380 : List Nat := [382]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_380 : first 5 96 380 = true := by
  apply first_of_domain (ys := ys5_96_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_280 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_280 : first 5 96 280 = true := by
  apply first_of_domain (ys := ys5_96_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_210 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_210 : first 5 96 210 = true := by
  apply first_of_domain (ys := ys5_96_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_122 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 140, 135, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_122 : first 5 96 122 = true := by
  apply first_of_domain (ys := ys5_96_122) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_20 : List Nat := [382, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 90, 80, 70, 60, 50, 44, 30]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_20 : first 5 96 20 = true := by
  apply first_of_domain (ys := ys5_96_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
