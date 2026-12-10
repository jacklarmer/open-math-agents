import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_356_340 : List Nat := [382, 380, 370, 360, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_340 : first 5 356 340 = true := by
  apply first_of_domain (ys := ys5_356_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_252 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_252 : first 5 356 252 = true := by
  apply first_of_domain (ys := ys5_356_252) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_170 : List Nat := [382, 380, 370, 360, 350, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 226, 210, 200, 190, 180, 174]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_170 : first 5 356 170 = true := by
  apply first_of_domain (ys := ys5_356_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_91 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_91 : first 5 356 91 = true := by
  apply first_of_domain (ys := ys5_356_91) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
