import GapHNNDefiningRelations.Article

namespace GapHNNDefiningRelations.Proofs
open Leanify.Types
open Function Monoid Coprod Multiplicative

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,A,B,f,x⟩
  exact ConGen.Rel.of _ _ ⟨x, rfl, rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,x⟩
  rfl⟩

end GapHNNDefiningRelations.Proofs
