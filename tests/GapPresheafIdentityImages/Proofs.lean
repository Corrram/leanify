import GapPresheafIdentityImages.Article

namespace GapPresheafIdentityImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  let e := PresheafOfModules.pullbackId.{0} D.R
  exact congrArg (Sigma.mk D) ((congrArg (fun t => CategoryTheory.CategoryStruct.comp (e.inv.app D.M) t) (e.hom.naturality D.h)).trans (by simp))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ D
  let e := PresheafOfModules.pushforwardId.{0} D.R
  exact congrArg (Sigma.mk D) ((congrArg (fun t => CategoryTheory.CategoryStruct.comp (e.inv.app D.M) t) (e.hom.naturality D.h)).trans (by simp))⟩

end GapPresheafIdentityImages.Proofs
