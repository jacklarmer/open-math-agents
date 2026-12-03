import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H1_R1
import SixSemantics
import SixClosed

namespace Mod110.Check

/-- A successful finite calculation rules out a collision-free nine-set in the
three-outsider child of the staged modulus-330 reduction. -/
theorem three_outsiders_of_verify (hcheck : verify = true) :
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro A hcard hzero hthree hgen hnon _ _ _ hcount
  change Mod330.Collision A
  by_contra hfree
  have hbad : Mod330.Bad A := ⟨hcard, hzero, hgen, hnon, hfree⟩
  obtain ⟨B, hc, h0, h1, hu, d, _, hmiss⟩ := Mod330.six_multiple_lift hbad hthree hcount
  exact verify_sound hcheck hc h0 h1 hu hmiss

end Mod110.Check

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H1_R1.H1 :=
  _root_.Mod110.Check.three_outsiders_of_verify _root_.Mod110.Check.SixClosed.closed
example : _root_.OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H1_R1.H1 := _root_.OMA.solution
#print axioms _root_.OMA.solution
