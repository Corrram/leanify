import GapCommutativeAlgebraCoproducts.Article

namespace GapCommutativeAlgebraCoproducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ D
  exact congrArg CategoryTheory.Arrow.mk ((CommAlgCat.binaryCofanIsColimit D.1 D.2.1).fac (CategoryTheory.Limits.BinaryCofan.mk D.2.2.2.1 D.2.2.2.2) (.mk .left))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ D
  exact congrArg CategoryTheory.Arrow.mk ((CommAlgCat.binaryCofanIsColimit D.1 D.2.1).fac (CategoryTheory.Limits.BinaryCofan.mk D.2.2.2.1 D.2.2.2.2) (.mk .right))⟩

end GapCommutativeAlgebraCoproducts.Proofs
