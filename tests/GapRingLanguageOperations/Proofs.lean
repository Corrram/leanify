import GapRingLanguageOperations.Article

namespace GapRingLanguageOperations.Proofs
open Leanify.Types FirstOrder.Language FirstOrder.Ring
local instance : CompatibleRing ℚ := compatibleRingOfRing ℚ

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨t,u,v⟩
  exact ⟨realize_add t u v, realize_mul t u v, realize_neg t v, realize_zero v, realize_one v⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro e
  dsimp only
  intro x
  rfl⟩

end GapRingLanguageOperations.Proofs
