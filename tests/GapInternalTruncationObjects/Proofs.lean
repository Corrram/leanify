import GapInternalTruncationObjects.Article

namespace GapInternalTruncationObjects.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,I,J,s,t,e,j,K,⟨u⟩,⟨h⟩⟩
  exact (HomologicalComplex.truncGE'.XIso K e h).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,I,J,s,t,e,j,K,⟨u⟩,⟨h⟩⟩
  exact (HomologicalComplex.truncGE'.XIsoOpcycles K e h).hom_inv_id⟩

end GapInternalTruncationObjects.Proofs
