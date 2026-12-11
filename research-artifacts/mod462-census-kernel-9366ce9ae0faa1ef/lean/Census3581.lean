import Census462Batch00
import Census462Batch01
import Census462Batch02
import Census462Batch03
import Census462Batch04
import Census462Batch05
import Census462Batch06
import Census462Batch07
import Census462Batch08
import Census462Batch09
import Census462Batch10
import Census462Batch11
import Census462Batch12
import Census462Batch13
import Census462Batch14
import Census462Batch15
import Census462Batch16
import Census462Batch17

namespace Mod462.Census

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
set_option Elab.async false

/-- The explicit list of canonical eight-point sets from the modulus-462 census. -/
def representatives : List (List V) :=
  ((((Batch00.rows ++ Batch01.rows) ++ (Batch02.rows ++ Batch03.rows)) ++ ((Batch04.rows ++ Batch05.rows) ++ (Batch06.rows ++ (Batch07.rows ++ Batch08.rows)))) ++ (((Batch09.rows ++ Batch10.rows) ++ (Batch11.rows ++ Batch12.rows)) ++ ((Batch13.rows ++ Batch14.rows) ++ (Batch15.rows ++ (Batch16.rows ++ Batch17.rows)))))

theorem count : representatives.length = 3581 := by
  simp only [representatives, List.length_append, Batch00.count, Batch01.count, Batch02.count, Batch03.count, Batch04.count, Batch05.count, Batch06.count, Batch07.count, Batch08.count, Batch09.count, Batch10.count, Batch11.count, Batch12.count, Batch13.count, Batch14.count, Batch15.count, Batch16.count, Batch17.count]

/-- Every displayed set generates the group, has pairwise nonunit differences,
and avoids centered collisions and overflow in every projection. -/
theorem all_representatives (xs : List V) (hx : xs ∈ representatives) :
    GeneratingEight xs.toFinset := by
  apply sound
  exact (append_checked (append_checked (append_checked (append_checked Batch00.checked Batch01.checked) (append_checked Batch02.checked Batch03.checked)) (append_checked (append_checked Batch04.checked Batch05.checked) (append_checked Batch06.checked (append_checked Batch07.checked Batch08.checked)))) (append_checked (append_checked (append_checked Batch09.checked Batch10.checked) (append_checked Batch11.checked Batch12.checked)) (append_checked (append_checked Batch13.checked Batch14.checked) (append_checked Batch15.checked (append_checked Batch16.checked Batch17.checked))))) xs hx

end Mod462.Census

#print axioms Mod462.Census.count
#print axioms Mod462.Census.all_representatives
