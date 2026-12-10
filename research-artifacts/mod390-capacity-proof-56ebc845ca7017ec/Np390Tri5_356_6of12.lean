import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_356_330 : List Nat := [380, 370, 360, 350, 340]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_330 : first 5 356 330 = true := by
  apply first_of_domain (ys := ys5_356_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_250 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_250 : first 5 356 250 = true := by
  apply first_of_domain (ys := ys5_356_250) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_160 : List Nat := [382, 380, 370, 360, 350, 340, 330, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 226, 220, 210, 200, 190, 180, 174, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_160 : first 5 356 160 = true := by
  apply first_of_domain (ys := ys5_356_160) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_90 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 290, 280, 278, 270, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_90 : first 5 356 90 = true := by
  apply first_of_domain (ys := ys5_356_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
