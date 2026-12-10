import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_96_310 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_310 : first 5 96 310 = true := by
  apply first_of_domain (ys := ys5_96_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_226 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 250, 240, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_226 : first 5 96 226 = true := by
  apply first_of_domain (ys := ys5_96_226) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_140 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 278, 270, 252, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_140 : first 5 96 140 = true := by
  apply first_of_domain (ys := ys5_96_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_44 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 122, 120, 110, 100, 90, 80, 70, 60, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_44 : first 5 96 44 = true := by
  apply first_of_domain (ys := ys5_96_44) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
