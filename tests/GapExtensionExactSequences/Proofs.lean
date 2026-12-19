import GapExtensionExactSequences.Article

namespace GapExtensionExactSequences.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,S,⟨s⟩,X,n⟩
  exact Abelian.Ext.covariantSequence_exact X s n (n+1) rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,⟨h⟩,S,⟨s⟩,X,n⟩
  exact Abelian.Ext.contravariantSequence_exact s X n (1+n) rfl⟩

end GapExtensionExactSequences.Proofs
