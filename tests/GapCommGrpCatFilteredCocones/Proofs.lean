import GapCommGrpCatFilteredCocones.Article

namespace GapCommGrpCatFilteredCocones.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ _ d
  exact congrArg (fun z => (⟨d,z⟩ : CommGrpCatFilteredVertex X)) (CategoryTheory.congr_fun ((CommGrpCat.FilteredColimits.colimitCoconeIsColimit.{0,0} d.1).fac d.2.1 d.2.2.1) d.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ _ d
  exact congrArg (fun z => (⟨d,z⟩ : CommGrpCatFilteredVertex X)) (CategoryTheory.congr_fun ((CommGrpCat.FilteredColimits.colimitCoconeIsColimit.{0,0} d.1).fac d.2.1 d.2.2.1) d.2.2.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ _ d
  exact congrArg (fun z => (⟨d,z⟩ : AddCommGrpCatFilteredVertex X)) (CategoryTheory.congr_fun ((AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit.{0,0} d.1).fac d.2.1 d.2.2.1) d.2.2.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ _ d
  exact congrArg (fun z => (⟨d,z⟩ : AddCommGrpCatFilteredVertex X)) (CategoryTheory.congr_fun ((AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit.{0,0} d.1).fac d.2.1 d.2.2.1) d.2.2.2)⟩

end GapCommGrpCatFilteredCocones.Proofs
