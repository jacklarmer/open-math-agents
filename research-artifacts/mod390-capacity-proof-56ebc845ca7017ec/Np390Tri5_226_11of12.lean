import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_226_304 : List Nat := [380, 370, 360, 356, 350, 340, 330, 320, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_304 : first 5 226 304 = true := by
  apply first_of_domain (ys := ys5_226_304) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_220 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 260, 252, 250, 240, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_220 : first 5 226 220 = true := by
  apply first_of_domain (ys := ys5_226_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_122 : List Nat := [382, 380, 370, 360, 356, 350, 340, 320, 310, 304, 300, 290, 280, 270, 265, 260, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_122 : first 5 226 122 = true := by
  apply first_of_domain (ys := ys5_226_122) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_40 : List Nat := [382, 380, 370, 356, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90, 70, 60, 50, 44]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_40 : first 5 226 40 = true := by
  apply first_of_domain (ys := ys5_226_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
