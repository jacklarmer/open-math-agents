import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_26_362 : List Nat := [418, 410, 400, 390, 380, 376, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_362 : first 5 26 362 = true := by
  apply first_of_domain (ys := ys5_26_362) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_300 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_300 : first 5 26 300 = true := by
  apply first_of_domain (ys := ys5_26_300) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_231 : List Nat := [376, 371, 355, 350, 306, 301, 285, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_231 : first 5 26 231 = true := by
  apply first_of_domain (ys := ys5_26_231) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_166 : List Nat := [418, 410, 400, 390, 380, 376, 371, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 300, 292, 278, 270, 260, 250, 240, 236, 231, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_166 : first 5 26 166 = true := by
  apply first_of_domain (ys := ys5_26_166) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_100 : List Nat := [418, 410, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_100 : first 5 26 100 = true := by
  apply first_of_domain (ys := ys5_26_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_26_40 : List Nat := [418, 410, 400, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96, 90, 82, 70, 68, 60, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_26_40 : first 5 26 40 = true := by
  apply first_of_domain (ys := ys5_26_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
