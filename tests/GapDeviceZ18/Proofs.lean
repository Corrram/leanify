import GapDeviceZ18.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceZ18.Proofs
open GapDeviceZ18 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact CategoryTheory.Functor.Faithful.of_iso (CategoryTheory.MonoidalCategory.rightUnitorNatIso _).symm⟩
end GapDeviceZ18.Proofs
