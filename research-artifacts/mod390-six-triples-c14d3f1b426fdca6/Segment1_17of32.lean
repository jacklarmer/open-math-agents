import Check130Parts
namespace Mod130.Check.SevenCert
private def ys1_111 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_111 : checkedFirst 1 111 = true := by
  apply first_of_domain (ys := ys1_111) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_79 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_79 : checkedFirst 1 79 = true := by
  apply first_of_domain (ys := ys1_79) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_47 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 92, 91, 90, 89, 88, 87, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_47 : checkedFirst 1 47 = true := by
  apply first_of_domain (ys := ys1_47) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_15 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_15 : checkedFirst 1 15 = true := by
  apply first_of_domain (ys := ys1_15) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
#print axioms ok1_15
end Mod130.Check.SevenCert
