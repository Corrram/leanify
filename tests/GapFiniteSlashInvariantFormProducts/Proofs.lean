import GapFiniteSlashInvariantFormProducts.Article

namespace GapFiniteSlashInvariantFormProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨k,f,u,z⟩
  exact Finset.prod_apply _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨k,f,u,z⟩
  exact Finset.prod_apply _ _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨k,l,f,g,z⟩
  rfl⟩

end GapFiniteSlashInvariantFormProducts.Proofs
