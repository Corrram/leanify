import GapSerreRelationFamilies.Article

namespace GapSerreRelationFamilies.Proofs
open Leanify.Types
open LieAlgebra

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,B,d,A,b⟩
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨b, rfl⟩)))))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,B,d,A,b⟩
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨b, rfl⟩))))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,B,d,A,b⟩
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨b, rfl⟩)))⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,B,d,A,b⟩
  exact Or.inl (Or.inl (Or.inr ⟨b, rfl⟩))⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨R,r,B,d,A,b⟩
  exact Or.inl (Or.inr ⟨b, rfl⟩)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro ⟨R,r,B,d,A,b⟩
  exact Or.inr ⟨b, rfl⟩⟩

end GapSerreRelationFamilies.Proofs
