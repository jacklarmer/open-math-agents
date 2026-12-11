import FermatWitness
import FermatMinimum

namespace A260946

/-- For every Fermat prime greater than 31, the least hypotenuse in A260946 is 15. -/
theorem fermat_least_hypotenuse {p m : ℕ} (hp : p.Prime)
    (form : p = 2^(2^m)+1) (gt : 31 < p) :
    IsLeast (primitiveHypotenuses p) 15 := by
  obtain ⟨r4,r5,r8,r3,r13⟩ := fermat_residues form gt
  constructor
  · exact ⟨9,12,by decide,by decide,by omega,by decide,by simpa using fermat_witness form hp gt⟩
  · exact fun _ mem => hypotenuse_at_least_fifteen hp gt r4 r5 r8 r3 r13 mem

end A260946

#print axioms A260946.fermat_least_hypotenuse
