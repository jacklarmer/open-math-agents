import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_226_360 : List Nat := [382, 380, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_360 : first 5 226 360 = true := by
  apply first_of_domain (ys := ys5_226_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_278 : List Nat := [382, 380, 370, 360, 356, 350, 340, 320, 310, 304, 300, 290, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_278 : first 5 226 278 = true := by
  apply first_of_domain (ys := ys5_226_278) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_180 : List Nat := [382, 380, 370, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 200, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_180 : first 5 226 180 = true := by
  apply first_of_domain (ys := ys5_226_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_96 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 122, 120, 110, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_96 : first 5 226 96 = true := by
  apply first_of_domain (ys := ys5_226_96) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
