import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_226_370 : List Nat := [382, 380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_370 : first 5 226 370 = true := by
  apply first_of_domain (ys := ys5_226_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_280 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_280 : first 5 226 280 = true := by
  apply first_of_domain (ys := ys5_226_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_190 : List Nat := [382, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_190 : first 5 226 190 = true := by
  apply first_of_domain (ys := ys5_226_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_100 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220, 210, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_100 : first 5 226 100 = true := by
  apply first_of_domain (ys := ys5_226_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_18 : List Nat := [380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 260, 252, 250, 240, 230, 220, 210, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90, 80, 70, 60, 50, 40, 30, 20]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_18 : first 5 226 18 = true := by
  apply first_of_domain (ys := ys5_226_18) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
