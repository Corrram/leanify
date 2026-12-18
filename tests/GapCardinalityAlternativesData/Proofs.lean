import GapCardinalityAlternativesData.Article

namespace GapCardinalityAlternativesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X h
  let : Subsingleton X.val := h
  exact Finite.of_injective (fun _ : X.val => ()) (fun _ _ _ => Subsingleton.elim _ _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X
  rfl⟩

end GapCardinalityAlternativesData.Proofs
