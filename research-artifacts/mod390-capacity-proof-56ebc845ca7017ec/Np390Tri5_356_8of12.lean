import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_356_310 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_310 : first 5 356 310 = true := by
  apply first_of_domain (ys := ys5_356_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_230 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_230 : first 5 356 230 = true := by
  apply first_of_domain (ys := ys5_356_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_148 : List Nat := [382, 380, 370, 360, 350, 340, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 250, 240, 230, 226, 220, 210, 200, 190, 180, 170, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_148 : first 5 356 148 = true := by
  apply first_of_domain (ys := ys5_356_148) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_70 : List Nat := [382, 380, 370, 360, 350, 340, 310, 304, 300, 290, 280, 278, 270, 265, 260, 250, 240, 230, 226, 220, 210, 200, 190, 180, 170, 160, 150, 148, 130, 122, 120, 110, 100, 96, 90, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_70 : first 5 356 70 = true := by
  apply first_of_domain (ys := ys5_356_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
