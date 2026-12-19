import GapRelativePresheafDifferentials.Article

namespace GapRelativePresheafDifferentials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  exact congrArg (fun y => (⟨D,y⟩ : PresheafDifferentialValue X)) (PresheafOfModulesOfCommRing.Derivation.congr_d ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' D.φ).fac D.D) (X := D.U) D.v)⟩

end GapRelativePresheafDifferentials.Proofs
