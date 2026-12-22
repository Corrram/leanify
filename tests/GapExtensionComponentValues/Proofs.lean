import GapExtensionComponentValues.Article

namespace GapExtensionComponentValues.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,I,s,K,L,f,i⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,I,s,K,L,f,i,j⟩
  rfl⟩

end GapExtensionComponentValues.Proofs
