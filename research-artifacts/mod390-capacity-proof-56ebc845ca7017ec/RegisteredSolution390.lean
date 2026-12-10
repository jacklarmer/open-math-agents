import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2
import Capacity390ViaTriples
import RegisteredGlobal390

/-! The registered projected-capacity theorem and its equivalent sharp bound
for arbitrary subsets of the residue ring modulo 390. -/

/-- The exact registered modulus-390 nine-point problem. -/
theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H2 :=
  Mod390.registry_capacity_via_triples

/-- The largest possible size of any pairwise-nonunit, centered-unique
subset of Z/390 is eight. -/
theorem Mod390.global_maximum_eight : IsGreatest Mod390.globalSizes 8 :=
  Mod390.registered_H2_iff_global_maximum.mp OMA.solution

#print axioms OMA.solution
#print axioms Mod390.global_maximum_eight
