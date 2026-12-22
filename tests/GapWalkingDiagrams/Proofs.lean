import GapWalkingDiagrams.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapWalkingDiagrams.Proofs
open GapWalkingDiagrams Leanify.Types CategoryTheory

theorem inhabitedMulticospan (J : JFMulticospanShapeOf) :
    JFCatHasObjOf (JFWalkingMulticospanOf J) ↔ JFMulticospanHasIndexOf J := by
  constructor
  · rintro ⟨i⟩
    change Limits.WalkingMulticospan J at i
    cases i with
    | left i => exact Or.inl ⟨i⟩
    | right i => exact Or.inr ⟨i⟩
  · rintro (i | i)
    · exact ⟨Limits.WalkingMulticospan.left i.some⟩
    · exact ⟨Limits.WalkingMulticospan.right i.some⟩

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  subst_vars
  apply inhabitedMulticospan⟩

theorem inhabitedMultispan (J : JFMultispanShapeOf) :
    JFCatHasObjOf (JFWalkingMultispanOf J) ↔ JFMultispanHasIndexOf J := by
  constructor
  · rintro ⟨i⟩
    change Limits.WalkingMultispan J at i
    cases i with
    | left i => exact Or.inl ⟨i⟩
    | right i => exact Or.inr ⟨i⟩
  · rintro (i | i)
    · exact ⟨Limits.WalkingMultispan.left i.some⟩
    · exact ⟨Limits.WalkingMultispan.right i.some⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  subst_vars
  apply inhabitedMultispan⟩

end GapWalkingDiagrams.Proofs
