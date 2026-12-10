import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_226_320 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_320 : first 5 226 320 = true := by
  apply first_of_domain (ys := ys5_226_320) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_240 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_240 : first 5 226 240 = true := by
  apply first_of_domain (ys := ys5_226_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_135 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_135 : first 5 226 135 = true := by
  apply first_of_domain (ys := ys5_226_135) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_50 : List Nat := [382, 380, 370, 360, 356, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 96, 90, 80, 70, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_50 : first 5 226 50 = true := by
  apply first_of_domain (ys := ys5_226_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
