import Check130Parts
namespace Mod130.Check.SevenCert
private def ys1_125 : List Nat := [128, 127]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_125 : checkedFirst 1 125 = true := by
  apply first_of_domain (ys := ys1_125) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_93 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_93 : checkedFirst 1 93 = true := by
  apply first_of_domain (ys := ys1_93) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_61 : List Nat := [128, 127, 126, 125, 124, 123, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 67, 66, 65, 64, 63]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_61 : checkedFirst 1 61 = true := by
  apply first_of_domain (ys := ys1_61) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_29 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_29 : checkedFirst 1 29 = true := by
  apply first_of_domain (ys := ys1_29) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
#print axioms ok1_29
end Mod130.Check.SevenCert
