import Check130Parts
namespace Mod130.Check.SevenCert
private def ys1_120 : List Nat := [128, 127, 126, 125, 124, 123, 122]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_120 : checkedFirst 1 120 = true := by
  apply first_of_domain (ys := ys1_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_88 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_88 : checkedFirst 1 88 = true := by
  apply first_of_domain (ys := ys1_88) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_56 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_56 : checkedFirst 1 56 = true := by
  apply first_of_domain (ys := ys1_56) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_24 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_24 : checkedFirst 1 24 = true := by
  apply first_of_domain (ys := ys1_24) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
#print axioms ok1_24
end Mod130.Check.SevenCert
