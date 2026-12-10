import ExceptionParts
namespace Mod130.Except.Cert
private def ys107 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok107 : checkedFirst 107 = true := by
  apply first_of_domain (ys := ys107) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys83 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok83 : checkedFirst 83 = true := by
  apply first_of_domain (ys := ys83) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys59 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 69, 68, 67, 66, 65, 64, 63, 62, 61]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok59 : checkedFirst 59 = true := by
  apply first_of_domain (ys := ys59) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys35 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 103, 102, 101, 100, 99, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok35 : checkedFirst 35 = true := by
  apply first_of_domain (ys := ys35) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys11 : List Nat := [128, 127, 126, 125, 124, 123, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 31, 30, 29, 28, 27, 26, 25, 24, 23, 20, 19, 18, 17, 16, 15, 14, 13]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok11 : checkedFirst 11 = true := by
  apply first_of_domain (ys := ys11) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
#print axioms ok11
end Mod130.Except.Cert
