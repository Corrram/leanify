import GapCartesianComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCartesianComparisons.Proofs
open GapCartesianComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c h S
  apply Limits.pullback.hom_ext
  · exact S.2.isoPullback_hom_fst.trans (Limits.pullback.lift_fst _ _ S.1.fac).symm
  · exact S.2.isoPullback_hom_snd.trans (Limits.pullback.lift_snd _ _ S.1.fac).symm⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c h S
  apply Limits.pushout.hom_ext
  · exact S.2.inl_isoPushout_inv.trans (Limits.pushout.inl_desc _ _ S.1.fac).symm
  · exact S.2.inr_isoPushout_inv.trans (Limits.pushout.inr_desc _ _ S.1.fac).symm⟩

end GapCartesianComparisons.Proofs
