import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_226_310 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_310 : first 5 226 310 = true := by
  apply first_of_domain (ys := ys5_226_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_230 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_230 : first 5 226 230 = true := by
  apply first_of_domain (ys := ys5_226_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_130 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_130 : first 5 226 130 = true := by
  apply first_of_domain (ys := ys5_226_130) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_44 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 122, 110, 100, 96, 90, 80, 70, 60, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_226_44 : first 5 226 44 = true := by
  apply first_of_domain (ys := ys5_226_44) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
