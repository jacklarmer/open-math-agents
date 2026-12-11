import Cover462Batch000
import Cover462Batch001
import Cover462Batch002
import Cover462Batch003
import Cover462Batch004
import Cover462Batch005
import Cover462Batch006
import Cover462Batch007
import Cover462Batch008
import Cover462Batch009

namespace Mod462.ExtensionCover

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def inventory : List Example :=
  B000.rows
  ++ B001.rows
  ++ B002.rows
  ++ B003.rows
  ++ B004.rows
  ++ B005.rows
  ++ B006.rows
  ++ B007.rows
  ++ B008.rows
  ++ B009.rows

theorem inventory_size : inventory.length = 3581 := by
  simp only [inventory, List.length_append, B000.count, B001.count, B002.count, B003.count, B004.count, B005.count, B006.count, B007.count, B008.count, B009.count]

theorem inventory_covers : inventory.all valid = true := by
  simp only [inventory, List.all_append, B000.checked, B001.checked, B002.checked, B003.checked, B004.checked, B005.checked, B006.checked, B007.checked, B008.checked, B009.checked, Bool.and_self]

theorem collision_at_a_listed_center (r : Example) (hr : r ∈ inventory)
    (x : V) (fresh : x ∉ r.1) :
    (r.2.1 ∈ r.1 ∧ BlockedAt r.1.toFinset r.2.1 x) ∨
    (r.2.2 ∈ r.1 ∧ BlockedAt r.1.toFinset r.2.2 x) :=
  sound ((List.all_eq_true.mp inventory_covers) r hr) x fresh

#print axioms inventory_size
#print axioms collision_at_a_listed_center
end Mod462.ExtensionCover
