import ExceptionParts
namespace Mod130.Except.Cert
private def ys123 : List Nat := [128, 127, 126, 125]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok123 : checkedFirst 123 = true := by
  apply first_of_domain (ys := ys123) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys99 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok99 : checkedFirst 99 = true := by
  apply first_of_domain (ys := ys99) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys75 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok75 : checkedFirst 75 = true := by
  apply first_of_domain (ys := ys75) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys51 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok51 : checkedFirst 51 = true := by
  apply first_of_domain (ys := ys51) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys27 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok27 : checkedFirst 27 = true := by
  apply first_of_domain (ys := ys27) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys3 : List Nat := [125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 7]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok3 : checkedFirst 3 = true := by
  apply first_of_domain (ys := ys3) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
#print axioms ok3
end Mod130.Except.Cert
