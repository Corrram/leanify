import GapFreeSheafCoproductLegs.Article

namespace GapFreeSheafCoproductLegs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  let _ := D.a
  let _ := D.b
  exact congrArg (fun y => (⟨D,y⟩ : LeftSheafSummandMap X)) (SheafOfModules.inl_freeSumIso_hom (R := D.R) D.I D.L)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ D
  let _ := D.a
  let _ := D.b
  exact congrArg (fun y => (⟨D,y⟩ : RightSheafSummandMap X)) (SheafOfModules.inr_freeSumIso_hom (R := D.R) D.I D.L)⟩

end GapFreeSheafCoproductLegs.Proofs
