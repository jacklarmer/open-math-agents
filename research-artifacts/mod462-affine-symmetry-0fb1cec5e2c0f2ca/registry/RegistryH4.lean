import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2
import H4AfterSix462

/-! The single remaining finite check implies the exact merged modulus-462 declaration. -/

/-- A registered H4 proof follows directly from the remaining finite equality. -/
theorem Mod462.registeredH4_of_checked (h : Mod462.Direct.checkGcdThree = true) :
  OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H4 :=
  Mod462.h4_of_checked_gcd_three h

#print axioms Mod462.registeredH4_of_checked
