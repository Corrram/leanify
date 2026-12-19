import GapAbelianImageLifts.Article

namespace GapAbelianImageLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact congrArg (fun z => (⟨D,z⟩ : AbelianImageArrow)) (AddCommGrpCat.image.lift_fac D.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact congrArg (fun z => (⟨D,z⟩ : AbelianImageArrow)) (AddCommGrpCat.image.lift_fac D.2.2.2)⟩

end GapAbelianImageLifts.Proofs
