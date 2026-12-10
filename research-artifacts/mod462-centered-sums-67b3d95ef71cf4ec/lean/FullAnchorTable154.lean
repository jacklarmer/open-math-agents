import FullAnchor154

namespace Mod154.FullAnchors

/-- The canonical seven-point representatives in the two independent finite censuses. -/
def representatives : List (List V) := [
  [0, 1, 3, 7, 15, 93, 123],
  [0, 1, 3, 7, 19, 39, 83],
  [0, 1, 3, 7, 61, 77, 123],
  [0, 1, 3, 7, 77, 129, 141],
  [0, 1, 3, 9, 19, 39, 81],
  [0, 1, 3, 9, 19, 41, 77],
  [0, 1, 3, 13, 89, 95, 119],
  [0, 1, 3, 26, 32, 65, 78],
  [0, 1, 3, 26, 65, 78, 109],
  [0, 1, 3, 30, 38, 61, 138],
  [0, 1, 3, 49, 55, 81, 93],
  [0, 1, 3, 59, 71, 77, 119],
  [0, 1, 3, 61, 69, 107, 123],
  [0, 1, 3, 61, 77, 107, 115],
  [0, 1, 4, 6, 18, 42, 76],
  [0, 1, 4, 6, 20, 32, 84],
  [0, 1, 4, 6, 30, 96, 108],
  [0, 1, 4, 6, 78, 122, 142],
  [0, 1, 4, 9, 20, 38, 78],
  [0, 1, 4, 12, 45, 67, 73],
  [0, 1, 4, 20, 38, 78, 86],
  [0, 1, 4, 40, 78, 86, 96],
  [0, 1, 5, 7, 17, 37, 77],
  [0, 1, 5, 7, 19, 43, 77],
  [0, 1, 5, 11, 13, 37, 77],
  [0, 1, 5, 13, 29, 31, 91],
  [0, 1, 5, 19, 21, 29, 77],
  [0, 1, 5, 21, 77, 85, 117],
  [0, 1, 5, 77, 93, 95, 129],
  [0, 1, 5, 77, 125, 135, 137],
  [0, 1, 6, 32, 70, 144, 146],
  [0, 1, 7, 19, 75, 77, 113],
  [0, 1, 9, 13, 77, 137, 139],
  [0, 1, 10, 48, 60, 78, 130]]

/-- The finite checks here concern the 34 displayed representatives. -/
theorem representatives_checked : ∀ xs ∈ representatives,
    xs.Nodup ∧ 5 ≤ (fullPoints xs).card := by decide +kernel

theorem representative_histogram :
    (representatives.countP (fun xs => (fullPoints xs).card == 5),
     representatives.countP (fun xs => (fullPoints xs).card == 6),
     representatives.countP (fun xs => (fullPoints xs).card == 7)) = (2, 20, 12) := by
  decide +kernel

/-- At least five individual old anchors in each representative realize every residue
as a difference of two centered subset sums. -/
theorem five_full_anchors {xs : List V} (h : xs ∈ representatives) :
    ∃ F ⊆ xs.toFinset, 5 ≤ F.card ∧
      ∀ a ∈ F, ∀ z : V, Differences.Difference a (xs.toFinset.erase a) z := by
  obtain ⟨hn,hc⟩ := representatives_checked xs h
  exact ⟨fullPoints xs, fullPoints_subset xs, hc, fun _ ha => fullPoints_sound hn ha⟩

end Mod154.FullAnchors

#print axioms Mod154.FullAnchors.five_full_anchors
#print axioms Mod154.FullAnchors.representative_histogram
