import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys15_236_314 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_314 : first 15 236 314 = true := by
  apply first_of_domain (ys := ys15_236_314) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_230 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_230 : first 15 236 230 = true := by
  apply first_of_domain (ys := ys15_236_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_132 : List Nat := [380, 370, 366, 360, 350, 330, 320, 314, 310, 300, 290, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 158, 150, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_132 : first 15 236 132 = true := by
  apply first_of_domain (ys := ys15_236_132) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_50 : List Nat := [380, 366, 360, 350, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 90, 80, 70, 60, 54]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes15_236_50 : first 15 236 50 = true := by
  apply first_of_domain (ys := ys15_236_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
