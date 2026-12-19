import GapGETruncationComponents.Article

namespace GapGETruncationComponents.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,I,J,s,t,e,K,i,⟨h⟩,⟨w⟩⟩
  exact (K.truncGEXIso e (i := i) rfl w).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,I,J,s,t,e,K,i,⟨h⟩,⟨w⟩⟩
  exact (K.truncGEXIsoOpcycles e (i := i) rfl w).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,I,J,s,t,e,K,i,⟨h⟩,⟨w⟩⟩
  exact (K.truncGE'XIsoOpcycles e (i := i) rfl w).hom_inv_id⟩

end GapGETruncationComponents.Proofs
