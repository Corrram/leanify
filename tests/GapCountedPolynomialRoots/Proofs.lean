import GapCountedPolynomialRoots.Article

namespace GapCountedPolynomialRoots.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ L _ _ b x _
  let _ := Classical.decEq L
  exact congrArg (Sigma.mk x.1) ((AlgebraicClosure.finEquivRoots (i := algebraMap K L) (f := x.1.val) x.1.property).apply_symm_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ L _ _ b x _ h
  let _ := Classical.decEq L
  exact (congrArg Fin.val ((AlgebraicClosure.finEquivRoots (i := algebraMap K L) (f := x.1.val) x.1.property).symm_apply_apply x.2)).trans h⟩

end GapCountedPolynomialRoots.Proofs
