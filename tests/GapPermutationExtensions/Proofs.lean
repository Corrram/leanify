import GapPermutationExtensions.Article

namespace GapPermutationExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X x
  let _ : DecidablePred (fun z => z ∈ x.1) := Classical.decPred _
  exact (Equiv.Perm.ofSubtype (p := fun z => z ∈ x.1)).map_mul x.2 x.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X x
  let _ : DecidablePred (fun z => z ∈ x.1) := Classical.decPred _
  exact (Equiv.Perm.subtypeCongrHom (fun z => z ∈ x.1)).map_mul x.2 x.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X x
  let _ : DecidablePred (fun z => z ∈ x.1) := Classical.decPred _
  exact (Equiv.Perm.extendDomainHom (p := fun z => z ∈ x.1) x.2.2.1).map_mul x.2.2.2 x.2.2.2⟩

end GapPermutationExtensions.Proofs
