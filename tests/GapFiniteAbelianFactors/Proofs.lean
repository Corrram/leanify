import GapFiniteAbelianFactors.Article

namespace GapFiniteAbelianFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro I _ d
  exact congrArg (fun z => (⟨d.1,d.2,z⟩ : AbelianProductMap I)) (AddCommGrpCat.biproductIsoPi_inv_comp_π d.1 d.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro I _ d
  rfl⟩

end GapFiniteAbelianFactors.Proofs
