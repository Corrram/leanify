import GapGlobalSheafPresentations.Article

namespace GapGlobalSheafPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ p h
  exact h.isFiniteType_generators⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ p h
  exact h.isFiniteType_relations⟩

end GapGlobalSheafPresentations.Proofs
