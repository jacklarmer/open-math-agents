import Check130Parts
namespace Mod130.Check.SevenCert
private def ys1_113 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_113 : checkedFirst 1 113 = true := by
  apply first_of_domain (ys := ys1_113) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_81 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_81 : checkedFirst 1 81 = true := by
  apply first_of_domain (ys := ys1_81) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_49 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_49 : checkedFirst 1 49 = true := by
  apply first_of_domain (ys := ys1_49) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_17 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_17 : checkedFirst 1 17 = true := by
  apply first_of_domain (ys := ys1_17) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
#print axioms ok1_17
end Mod130.Check.SevenCert
