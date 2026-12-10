import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2
import GlobalEight390

/-! Equivalence of the registered modulus-390 projection problem with the
unrestricted maximum size of a set having distinct centered subset sums. -/

namespace Mod390

/-- The exact registered modulus-390 task is equivalent to a sharp maximum
for arbitrary sets, with no distinguished anchor or generation hypothesis. -/
theorem registered_H2_iff_global_maximum :
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H2 ↔
      IsGreatest globalSizes 8 :=
  registered_iff_global_maximum

#print axioms registered_H2_iff_global_maximum
end Mod390
