import Capacity390ViaTriples
import GlobalEight390

/-! The unnormalized extremum as a direct consequence of the fully verified capacity theorem. -/

theorem Mod390.unrestricted_maximum_eight : IsGreatest Mod390.globalSizes 8 :=
  Mod390.global_maximum_of_registered Mod390.registry_capacity_via_triples

#print axioms Mod390.unrestricted_maximum_eight
