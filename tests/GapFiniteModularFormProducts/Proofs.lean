import GapFiniteModularFormProducts.Article

namespace GapFiniteModularFormProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨k,f,u,z⟩
  exact Finset.prod_apply _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨k,f,u,z⟩
  exact Finset.prod_apply _ _ _⟩

end GapFiniteModularFormProducts.Proofs
