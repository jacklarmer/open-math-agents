import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_12_404 : List Nat := [410]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_404 : first 5 12 404 = true := by
  apply first_of_domain (ys := ys5_12_404) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_340 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_340 : first 5 12 340 = true := by
  apply first_of_domain (ys := ys5_12_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_278 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_278 : first 5 12 278 = true := by
  apply first_of_domain (ys := ys5_12_278) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_210 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 357, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 287, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_210 : first 5 12 210 = true := by
  apply first_of_domain (ys := ys5_12_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_145 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 357, 355, 350, 348, 340, 334, 330, 320, 310, 300, 264, 260, 250, 240, 236, 230, 222, 220, 217, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_145 : first 5 12 145 = true := by
  apply first_of_domain (ys := ys5_12_145) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_77 : List Nat := [357, 292, 287, 285, 280, 222, 217, 215, 210, 152, 145, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_77 : first 5 12 77 = true := by
  apply first_of_domain (ys := ys5_12_77) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
