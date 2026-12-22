import GapModuleUniversalPresentations.Article

namespace GapModuleUniversalPresentations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,J,j,F,i⟩
  exact map_zero _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M⟩
  infer_instance⟩

end GapModuleUniversalPresentations.Proofs
