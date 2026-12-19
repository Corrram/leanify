import GapFreeProductHeadOperations.Article

namespace GapFreeProductHeadOperations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ I x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ I x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ I x
  change (x.2.2.inv.inv.prod)⁻¹ = x.2.2.prod⁻¹
  rw [Monoid.CoprodI.NeWord.inv_prod, Monoid.CoprodI.NeWord.inv_prod, inv_inv]⟩

end GapFreeProductHeadOperations.Proofs
