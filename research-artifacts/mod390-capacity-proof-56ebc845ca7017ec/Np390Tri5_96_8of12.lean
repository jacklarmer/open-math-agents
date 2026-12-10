import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_96_330 : List Nat := [382, 380, 370, 360, 356, 350, 340]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_330 : first 5 96 330 = true := by
  apply first_of_domain (ys := ys5_96_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_240 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_240 : first 5 96 240 = true := by
  apply first_of_domain (ys := ys5_96_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_150 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 290, 280, 278, 270, 265, 260, 252, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_150 : first 5 96 150 = true := by
  apply first_of_domain (ys := ys5_96_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_60 : List Nat := [382, 380, 370, 360, 356, 350, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 110, 100, 90, 80, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_96_60 : first 5 96 60 = true := by
  apply first_of_domain (ys := ys5_96_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
