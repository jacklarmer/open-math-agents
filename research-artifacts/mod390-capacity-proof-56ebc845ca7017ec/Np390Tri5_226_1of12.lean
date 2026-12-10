import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_226_380 : List Nat := [382]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_380 : first 5 226 380 = true := by
  apply first_of_domain (ys := ys5_226_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_290 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_290 : first 5 226 290 = true := by
  apply first_of_domain (ys := ys5_226_290) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_200 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 250, 240, 230, 220, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_200 : first 5 226 200 = true := by
  apply first_of_domain (ys := ys5_226_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_110 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 278, 270, 265, 260, 252, 250, 240, 230, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_110 : first 5 226 110 = true := by
  apply first_of_domain (ys := ys5_226_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_20 : List Nat := [382, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90, 80, 70, 60, 50, 44, 30]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_20 : first 5 226 20 = true := by
  apply first_of_domain (ys := ys5_226_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
