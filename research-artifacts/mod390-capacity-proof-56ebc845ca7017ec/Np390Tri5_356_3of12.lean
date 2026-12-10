import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_356_360 : List Nat := [382, 380, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_360 : first 5 356 360 = true := by
  apply first_of_domain (ys := ys5_356_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_265 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_265 : first 5 356 265 = true := by
  apply first_of_domain (ys := ys5_356_265) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_180 : List Nat := [382, 380, 370, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 200, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_180 : first 5 356 180 = true := by
  apply first_of_domain (ys := ys5_356_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_100 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_100 : first 5 356 100 = true := by
  apply first_of_domain (ys := ys5_356_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
