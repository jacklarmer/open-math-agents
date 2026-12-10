import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_226_350 : List Nat := [382, 380, 370, 360, 356]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_350 : first 5 226 350 = true := by
  apply first_of_domain (ys := ys5_226_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_260 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_260 : first 5 226 260 = true := by
  apply first_of_domain (ys := ys5_226_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_150 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 290, 280, 278, 270, 265, 260, 252, 230, 220, 210, 200, 190, 180, 170, 160]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_150 : first 5 226 150 = true := by
  apply first_of_domain (ys := ys5_226_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_80 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_80 : first 5 226 80 = true := by
  apply first_of_domain (ys := ys5_226_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
