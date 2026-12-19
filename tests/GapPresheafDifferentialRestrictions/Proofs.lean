import GapPresheafDifferentialRestrictions.Article

namespace GapPresheafDifferentialRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  exact congrArg (fun y => (⟨D,y⟩ : DifferentialSectionResult X)) (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d D.φ D.g D.v)⟩

end GapPresheafDifferentialRestrictions.Proofs
