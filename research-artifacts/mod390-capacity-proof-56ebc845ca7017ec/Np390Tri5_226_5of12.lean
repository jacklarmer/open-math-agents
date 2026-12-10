import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_226_351 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_351 : first 5 226 351 = true := by
  apply first_of_domain (ys := ys5_226_351) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_265 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_265 : first 5 226 265 = true := by
  apply first_of_domain (ys := ys5_226_265) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_160 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 220, 210, 200, 190, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_160 : first 5 226 160 = true := by
  apply first_of_domain (ys := ys5_226_160) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_90 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 304, 290, 280, 278, 270, 260, 252, 250, 240, 230, 220, 210, 200, 190, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_90 : first 5 226 90 = true := by
  apply first_of_domain (ys := ys5_226_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
