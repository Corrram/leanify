import GapClassAndArrayData.Article

namespace GapClassAndArrayData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x y h
  exact Class.ofSet.inj h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro A i rfl
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro A x rfl
  exact sq_nonneg _⟩

end GapClassAndArrayData.Proofs
