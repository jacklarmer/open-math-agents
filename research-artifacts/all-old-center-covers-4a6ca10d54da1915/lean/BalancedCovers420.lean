import Cover420Batch000
import Cover420Batch001
import Cover420Batch002
import Cover420Batch003
import Cover420Batch004
import Cover420Batch005
import Cover420Batch006
import Cover420Batch007
import Cover420Batch008
import Cover420Batch009
import Cover420Batch010
import Cover420Batch011
import Cover420Batch012
import Cover420Batch013
import Cover420Batch014
import Cover420Batch015
import Cover420Batch016
import Cover420Batch017
import Cover420Batch018
import Cover420Batch019
import Cover420Batch020
import Cover420Batch021
import Cover420Batch022
import Cover420Batch023
import Cover420Batch024
import Cover420Batch025
import Cover420Batch026
import Cover420Batch027
import Cover420Batch028

namespace Mod420.ExtensionCover

private structure Chunk where
  rows : List Example
  count : ℕ
  checked : rows.all valid = true
  size : rows.length = count

private def join (x y : Chunk) : Chunk where
  rows := x.rows ++ y.rows
  count := x.count + y.count
  checked := by rw [List.all_append, x.checked, y.checked]; rfl
  size := by rw [List.length_append, x.size, y.size]

private def census : Chunk :=
  (join (join (join (join (join ⟨B000.rows, 384, B000.checked, B000.count⟩ ⟨B001.rows, 384, B001.checked, B001.count⟩) (join ⟨B002.rows, 384, B002.checked, B002.count⟩ ⟨B003.rows, 384, B003.checked, B003.count⟩)) (join (join ⟨B004.rows, 384, B004.checked, B004.count⟩ ⟨B005.rows, 384, B005.checked, B005.count⟩) (join ⟨B006.rows, 384, B006.checked, B006.count⟩ ⟨B007.rows, 384, B007.checked, B007.count⟩))) (join (join (join ⟨B008.rows, 384, B008.checked, B008.count⟩ ⟨B009.rows, 384, B009.checked, B009.count⟩) (join ⟨B010.rows, 384, B010.checked, B010.count⟩ ⟨B011.rows, 384, B011.checked, B011.count⟩)) (join (join ⟨B012.rows, 384, B012.checked, B012.count⟩ ⟨B013.rows, 384, B013.checked, B013.count⟩) (join ⟨B014.rows, 384, B014.checked, B014.count⟩ ⟨B015.rows, 384, B015.checked, B015.count⟩)))) (join (join (join (join ⟨B016.rows, 384, B016.checked, B016.count⟩ ⟨B017.rows, 384, B017.checked, B017.count⟩) (join ⟨B018.rows, 384, B018.checked, B018.count⟩ ⟨B019.rows, 384, B019.checked, B019.count⟩)) (join (join ⟨B020.rows, 384, B020.checked, B020.count⟩ ⟨B021.rows, 384, B021.checked, B021.count⟩) (join ⟨B022.rows, 384, B022.checked, B022.count⟩ ⟨B023.rows, 384, B023.checked, B023.count⟩))) (join (join (join ⟨B024.rows, 384, B024.checked, B024.count⟩ ⟨B025.rows, 384, B025.checked, B025.count⟩) (join ⟨B026.rows, 384, B026.checked, B026.count⟩ ⟨B027.rows, 384, B027.checked, B027.count⟩)) ⟨B028.rows, 288, B028.checked, B028.count⟩)))

def inventory : List Example := census.rows

theorem inventory_size : inventory.length = 11040 := census.size
theorem inventory_covers : inventory.all valid = true := census.checked

theorem collision_at_a_listed_center (r : Example) (hr : r ∈ inventory)
    (x : V) (fresh : x ∉ r.1) :
    (r.2.1 ∈ r.1 ∧ BlockedAt r.1.toFinset r.2.1 x) ∨
    (r.2.2 ∈ r.1 ∧ BlockedAt r.1.toFinset r.2.2 x) :=
  sound ((List.all_eq_true.mp inventory_covers) r hr) x fresh

#print axioms inventory_size
#print axioms collision_at_a_listed_center
end Mod420.ExtensionCover
