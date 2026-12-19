import GapChosenExtremalObjects.Article

namespace GapChosenExtremalObjects.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,⟨h⟩,k⟩
  exact (initialIsoIsInitial k).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,⟨h⟩,k⟩
  exact (terminalIsoIsTerminal k).inv_hom_id⟩

end GapChosenExtremalObjects.Proofs
