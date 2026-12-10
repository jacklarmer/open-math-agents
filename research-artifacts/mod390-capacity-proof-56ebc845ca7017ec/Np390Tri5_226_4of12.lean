import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_226_356 : List Nat := [382, 380, 370, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_356 : first 5 226 356 = true := by
  apply first_of_domain (ys := ys5_226_356) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_270 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_270 : first 5 226 270 = true := by
  apply first_of_domain (ys := ys5_226_270) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_170 : List Nat := [382, 380, 370, 360, 356, 350, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 210, 200, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_170 : first 5 226 170 = true := by
  apply first_of_domain (ys := ys5_226_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_91 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_91 : first 5 226 91 = true := by
  apply first_of_domain (ys := ys5_226_91) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
