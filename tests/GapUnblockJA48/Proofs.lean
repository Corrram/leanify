import GapUnblockJA48.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA48.Proofs
open GapUnblockJA48 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ L _ _ x y h; exact ((ConjRootClass.mk_eq_mk.1 (ConjRootClass.mem_carrier.1 h)) : IsConjRoot K y x).symm⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ L _ _ x y h
  rw [← ConjRootClass.mk_neg, ConjRootClass.carrier_neg, Set.neg_mem_neg]; exact h⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro R _ I _ _ _ A hA B hB _ _
  exact ⟨⟨(Matrix.isUnit_iff_isUnit_det _).1 hA, fun _ => (Matrix.isUnit_iff_isUnit_det _).1 hB⟩, fun _ => (Matrix.isUnit_iff_isUnit_det _).1 (hA.mul hB)⟩, by
  unfold claim2; rintro R _ I _ _ _ A hA B hB _ _ ⟨rfl, rfl⟩
  rw [dite_eq_left ((Matrix.isUnit_iff_isUnit_det _).1 hA), dite_eq_left ((Matrix.isUnit_iff_isUnit_det _).1 hB), dite_eq_left ((Matrix.isUnit_iff_isUnit_det _).1 (hA.mul hB)), ← map_mul]
  congr 1; exact Units.ext rfl⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro R _ I _ _ _ A hA S hS _ _ _; exact ⟨(Matrix.isUnit_iff_isUnit_det _).1 hA, fun _ => (Matrix.isUnit_iff_isUnit_det _).1 (hS.mul hA)⟩, by
  unfold claim3; rintro R _ I _ _ _ A hA S hS c _ rfl rfl
  have e : Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mk'' _ ((Matrix.isUnit_iff_isUnit_det _).1 hS)) = 1 := by
    refine Matrix.ProjGenLinGroup.mk_eq_one.2 (Subgroup.mem_center_iff.2 fun g => Units.ext ?_)
    exact (Matrix.scalar_commute c (fun r => Commute.all c r) g.1).symm
  rw [dite_eq_left ((Matrix.isUnit_iff_isUnit_det _).1 hA), dite_eq_left ((Matrix.isUnit_iff_isUnit_det _).1 (hS.mul hA)), ← one_mul (Matrix.ProjGenLinGroup.mk _), ← e, ← map_mul]
  congr 1; exact Units.ext rfl⟩

end GapUnblockJA48.Proofs
