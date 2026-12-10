import Check130Parts
namespace Mod130.Check.SevenCert
private def ys1_123 : List Nat := [128, 127, 126, 125]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_123 : checkedFirst 1 123 = true := by
  apply first_of_domain (ys := ys1_123) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_91 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_91 : checkedFirst 1 91 = true := by
  apply first_of_domain (ys := ys1_91) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_59 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 69, 68, 67, 66, 65, 64, 63, 62, 61]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_59 : checkedFirst 1 59 = true := by
  apply first_of_domain (ys := ys1_59) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_27 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_27 : checkedFirst 1 27 = true := by
  apply first_of_domain (ys := ys1_27) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
#print axioms ok1_27
end Mod130.Check.SevenCert
