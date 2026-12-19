import GapFiniteChainEndpoints.Article

namespace GapFiniteChainEndpoints.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,k⟩
  intro f
  exact Subsingleton.elim _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,k⟩
  intro f
  exact Subsingleton.elim _ _⟩

end GapFiniteChainEndpoints.Proofs
