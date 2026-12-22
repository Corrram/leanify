import GapCompactlyGeneratedRepresentations.Article

namespace GapCompactlyGeneratedRepresentations.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,x⟩
  exact Equiv.apply_symm_apply _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,g⟩
  exact CondensedSet.fullyFaithfulCompactlyGeneratedToCondensedSet.preimage_map g⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro S
  exact Iso.inv_hom_id _⟩

end GapCompactlyGeneratedRepresentations.Proofs
