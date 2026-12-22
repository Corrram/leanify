import GapAlgebraicGenerators.Article

namespace GapAlgebraicGenerators.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ E _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ E _ _ x
  exact congrArg Subtype.val (Algebra.adjoin.powerBasis'_gen x.property)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro F _ E _ _ x
  exact congrArg Subtype.val (IntermediateField.adjoinRootEquivAdjoin_apply_root F x.property)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro F _ E _ _ x
  exact congrArg Subtype.val (Algebra.adjoin.powerBasis'_gen x.property)⟩

end GapAlgebraicGenerators.Proofs
