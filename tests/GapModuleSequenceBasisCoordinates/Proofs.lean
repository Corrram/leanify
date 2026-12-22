import GapModuleSequenceBasisCoordinates.Article

namespace GapModuleSequenceBasisCoordinates.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,I,J,⟨h⟩,b,c,x⟩
  exact ((ModuleCat.Basis.ofShortExact h b c).repr).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,x⟩
  exact (ringEquivEndForget₂ R).symm_apply_apply x⟩

end GapModuleSequenceBasisCoordinates.Proofs
