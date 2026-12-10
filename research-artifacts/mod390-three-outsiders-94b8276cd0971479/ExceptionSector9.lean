import ExceptionParts
namespace Mod130.Except.Cert
private def ys119 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok119 : checkedFirst 119 = true := by
  apply first_of_domain (ys := ys119) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys95 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok95 : checkedFirst 95 = true := by
  apply first_of_domain (ys := ys95) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys71 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 81, 80, 79, 78, 77, 76, 75, 74, 73]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok71 : checkedFirst 71 = true := by
  apply first_of_domain (ys := ys71) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys47 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 92, 91, 90, 89, 88, 87, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok47 : checkedFirst 47 = true := by
  apply first_of_domain (ys := ys47) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys23 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok23 : checkedFirst 23 = true := by
  apply first_of_domain (ys := ys23) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
#print axioms ok23
end Mod130.Except.Cert
