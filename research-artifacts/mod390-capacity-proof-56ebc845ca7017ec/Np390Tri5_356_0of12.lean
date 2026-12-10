import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_356_382 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_382 : first 5 356 382 = true := by
  apply first_of_domain (ys := ys5_356_382) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_280 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_280 : first 5 356 280 = true := by
  apply first_of_domain (ys := ys5_356_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_210 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_210 : first 5 356 210 = true := by
  apply first_of_domain (ys := ys5_356_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_122 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_122 : first 5 356 122 = true := by
  apply first_of_domain (ys := ys5_356_122) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_30 : List Nat := [382, 380, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90, 80, 70, 50, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_30 : first 5 356 30 = true := by
  apply first_of_domain (ys := ys5_356_30) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
