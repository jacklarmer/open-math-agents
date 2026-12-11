import Np420Triple
namespace Mod420.Check.Triples.Numeric
private def ys5_12_380 : List Nat := [410, 404, 400, 390]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_380 : first 5 12 380 = true := by
  apply first_of_domain (ys := ys5_12_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_320 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_320 : first 5 12 320 = true := by
  apply first_of_domain (ys := ys5_12_320) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_260 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 350, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_260 : first 5 12 260 = true := by
  apply first_of_domain (ys := ys5_12_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_194 : List Nat := [410, 404, 400, 390, 380, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 240, 230, 222, 220, 215, 210, 208, 200]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_194 : first 5 12 194 = true := by
  apply first_of_domain (ys := ys5_12_194) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_130 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 292, 280, 270, 264, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_130 : first 5 12 130 = true := by
  apply first_of_domain (ys := ys5_12_130) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_12_68 : List Nat := [410, 404, 400, 390, 380, 370, 348, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 120, 110, 100, 96, 90, 82]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem yes5_12_68 : first 5 12 68 = true := by
  apply first_of_domain (ys := ys5_12_68) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod420.Check.Triples.Numeric
