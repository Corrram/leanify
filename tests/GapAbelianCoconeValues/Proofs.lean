import GapAbelianCoconeValues.Article

namespace GapAbelianCoconeValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ d
  let := Classical.typeDecidableEq X
  exact congrArg (fun z => (⟨d,z⟩ : AbelianCoconeValue X)) (AddCommGrpCat.Colimits.Quot.ι_desc d.1 d.2.1 d.2.2.1 d.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ d
  let := Classical.typeDecidableEq X
  exact congrArg (fun z => (⟨d,z⟩ : AbelianCoconeValue X)) (AddCommGrpCat.Colimits.Quot.ι_desc d.1 d.2.1 d.2.2.1 d.2.2.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ d
  let := Classical.typeDecidableEq X
  exact congrArg (fun z => (⟨d,z⟩ : AbelianCoconeValue X)) (CategoryTheory.congr_fun ((AddCommGrpCat.Colimits.colimitCoconeIsColimit d.1).fac d.2.1 d.2.2.1) d.2.2.2)⟩

end GapAbelianCoconeValues.Proofs
