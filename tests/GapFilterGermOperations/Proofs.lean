import GapFilterGermOperations.Article

namespace GapFilterGermOperations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,l,f⟩
  intro B m g h
  exact Filter.Germ.compTendsto'_coe f h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,l,f⟩
  induction f using Filter.Germ.inductionOn with
  | h g => exact ⟨rfl,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,l,f,g⟩
  exact ⟨rfl,Iff.rfl⟩⟩

end GapFilterGermOperations.Proofs
