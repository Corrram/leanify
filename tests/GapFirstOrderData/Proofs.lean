import GapFirstOrderData.Article

namespace GapFirstOrderData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro M _ f g rfl
  exact f.symm_symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro M _ f A h
  exact ⟨f.dom, Set.ext fun x => (h x).symm⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro M _ N A h
  exact ⟨N.toSubstructure, Set.ext fun x => (h x).symm, N.isElementary'⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro M _ A B rfl
  exact compl_compl A⟩

end GapFirstOrderData.Proofs
