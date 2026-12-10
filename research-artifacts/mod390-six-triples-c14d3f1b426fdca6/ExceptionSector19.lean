import ExceptionParts
namespace Mod130.Except.Cert
private def ys109 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok109 : checkedFirst 109 = true := by
  apply first_of_domain (ys := ys109) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys85 : List Nat := [128, 127, 126, 125, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok85 : checkedFirst 85 = true := by
  apply first_of_domain (ys := ys85) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys61 : List Nat := [128, 127, 126, 125, 124, 123, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 67, 66, 65, 64, 63]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok61 : checkedFirst 61 = true := by
  apply first_of_domain (ys := ys61) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys37 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok37 : checkedFirst 37 = true := by
  apply first_of_domain (ys := ys37) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys13 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok13 : checkedFirst 13 = true := by
  apply first_of_domain (ys := ys13) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
#print axioms ok13
end Mod130.Except.Cert
