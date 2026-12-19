import GapPrimeModuleLifts.Article

namespace GapPrimeModuleLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  let _ := x.1.property
  change IsLocalizedModule x.1.val.primeCompl (LocalizedModule.mkLinearMap x.1.val.primeCompl x.2)
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  let _ := x.1.property
  exact congrArg (fun y => (⟨x.1,x.2.1,x.2.2.1,y⟩ : PrimeModuleArrow R)) (IsLocalizedModule.lift_comp x.1.val.primeCompl (LocalizedModule.mkLinearMap x.1.val.primeCompl x.2.1) x.2.2.2.1 x.2.2.2.2.down)⟩

end GapPrimeModuleLifts.Proofs
