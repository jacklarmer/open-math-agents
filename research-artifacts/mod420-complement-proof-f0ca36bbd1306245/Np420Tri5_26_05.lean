import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_26_376 : List Nat := [418, 410, 400, 390, 380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_376 : first 5 26 376 = true := by
  apply first_of_domain (ys := ys5_26_376) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_310 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_310 : first 5 26 310 = true := by
  apply first_of_domain (ys := ys5_26_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_250 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_250 : first 5 26 250 = true := by
  apply first_of_domain (ys := ys5_26_250) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_190 : List Nat := [418, 410, 400, 390, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 236, 222, 220, 215, 210, 208, 200, 194]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_190 : first 5 26 190 = true := by
  apply first_of_domain (ys := ys5_26_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_124 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 340, 334, 330, 320, 310, 300, 292, 278, 264, 260, 250, 240, 236, 230, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 138, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_124 : first 5 26 124 = true := by
  apply first_of_domain (ys := ys5_26_124) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_60 : List Nat := [418, 410, 400, 390, 380, 376, 362, 350, 348, 340, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 110, 100, 96, 90, 82, 80, 75, 70, 68]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_60 : first 5 26 60 = true := by
  apply first_of_domain (ys := ys5_26_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
