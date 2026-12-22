import GapWordOperations.Article

namespace GapWordOperations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X w
  exact List.Vector.get_map₂ _ _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X w
  exact List.Vector.get_map _ _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X w
  exact List.Vector.get_replicate _ _⟩

end GapWordOperations.Proofs
