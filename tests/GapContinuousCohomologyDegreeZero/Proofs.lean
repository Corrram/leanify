import GapContinuousCohomologyDegreeZero.Article

namespace GapContinuousCohomologyDegreeZero.Proofs
open Leanify.Types

set_option maxHeartbeats 900000 in
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,t,⟨a⟩,A,x⟩
  exact congrArg (fun f : CategoryTheory.End A.invariants => f.hom x) (ContinuousCohomology.zeroIso A).inv_hom_id⟩

set_option maxHeartbeats 900000 in
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,t,⟨a⟩,A,x⟩
  exact CategoryTheory.Iso.hom_inv_id_apply (ContinuousCohomology.cocycles₀Iso A) x⟩

set_option maxHeartbeats 900000 in
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G,g,t,⟨a⟩,A,x⟩
  exact (ContinuousCohomology.d₀kerIso A).apply_symm_apply x⟩

end GapContinuousCohomologyDegreeZero.Proofs
