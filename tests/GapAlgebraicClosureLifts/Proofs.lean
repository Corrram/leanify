import GapAlgebraicClosureLifts.Article

namespace GapAlgebraicClosureLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ L _ f x
  exact (IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure L) f).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ L _ f
  exact f.surjective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ L _ f g _ x
  exact g.2.val.symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro K _ L _ f x
  let _ := f.val
  let _ := f.property
  exact (IsAlgClosure.equivOfAlgebraic K L (AlgebraicClosure L) (AlgebraicClosure K)).apply_symm_apply x⟩

end GapAlgebraicClosureLifts.Proofs
