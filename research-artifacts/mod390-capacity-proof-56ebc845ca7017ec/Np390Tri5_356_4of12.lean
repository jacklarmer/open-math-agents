import Np390Triple390
namespace Mod390.Check.Triples.Numeric
private def ys5_356_350 : List Nat := [382, 380, 370, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_350 : first 5 356 350 = true := by
  apply first_of_domain (ys := ys5_356_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_260 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_260 : first 5 356 260 = true := by
  apply first_of_domain (ys := ys5_356_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_174 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 252, 240, 230, 220, 210, 200, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_174 : first 5 356 174 = true := by
  apply first_of_domain (ys := ys5_356_174) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_96 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 250, 240, 230, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 122, 120, 110, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_356_96 : first 5 356 96 = true := by
  apply first_of_domain (ys := ys5_356_96) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
