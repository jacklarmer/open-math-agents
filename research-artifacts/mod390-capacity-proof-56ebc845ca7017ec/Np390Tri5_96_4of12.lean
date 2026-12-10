import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_96_356 : List Nat := [382, 380, 370, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_356 : first 5 96 356 = true := by
  apply first_of_domain (ys := ys5_96_356) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_265 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_265 : first 5 96 265 = true := by
  apply first_of_domain (ys := ys5_96_265) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_180 : List Nat := [382, 380, 370, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 200, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_180 : first 5 96 180 = true := by
  apply first_of_domain (ys := ys5_96_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_100 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_100 : first 5 96 100 = true := by
  apply first_of_domain (ys := ys5_96_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
