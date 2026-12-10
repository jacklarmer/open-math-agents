import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_356_304 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_304 : first 5 356 304 = true := by
  apply first_of_domain (ys := ys5_356_304) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_226 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 252, 250, 240, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_226 : first 5 356 226 = true := by
  apply first_of_domain (ys := ys5_356_226) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_140 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 278, 270, 252, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_140 : first 5 356 140 = true := by
  apply first_of_domain (ys := ys5_356_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_60 : List Nat := [382, 380, 370, 360, 350, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 110, 100, 96, 90, 80, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_60 : first 5 356 60 = true := by
  apply first_of_domain (ys := ys5_356_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
