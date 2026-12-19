import GapModuleLocalizationFunctor.Article

namespace GapModuleLocalizationFunctor.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ b x _
  let d := x.1
  exact congrArg (Sigma.mk d) (IsLocalizedModule.map_apply d.1 (d.2.1.localizedModuleMkLinearMap d.1) (d.2.2.1.localizedModuleMkLinearMap d.1) d.2.2.2.hom x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ b x _ h
  let d := x.1
  exact (congrArg (ModuleCat.localizedModuleMap d.1 d.2.2.2).hom h).trans (map_zero _)⟩

end GapModuleLocalizationFunctor.Proofs
