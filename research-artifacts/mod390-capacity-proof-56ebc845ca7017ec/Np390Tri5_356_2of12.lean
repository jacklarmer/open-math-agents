import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_356_370 : List Nat := [382, 380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_370 : first 5 356 370 = true := by
  apply first_of_domain (ys := ys5_356_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_270 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_270 : first 5 356 270 = true := by
  apply first_of_domain (ys := ys5_356_270) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_190 : List Nat := [382, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_190 : first 5 356 190 = true := by
  apply first_of_domain (ys := ys5_356_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_110 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 278, 270, 265, 260, 252, 250, 240, 230, 226, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_110 : first 5 356 110 = true := by
  apply first_of_domain (ys := ys5_356_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_18 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90, 80, 60, 50, 40, 30, 20]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_18 : first 5 356 18 = true := by
  apply first_of_domain (ys := ys5_356_18) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
