import GapFunctorialFactors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFunctorialFactors.Proofs
open GapFunctorialFactors Leanify.Types CategoryTheory

theorem factorMono {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f : X ⟶ Y)
    (P : JFCellFactorizationDataOf C) (h : Mono f) : Mono (JFCellFirstFactorOf f P) := by
  exact mono_of_mono_fac (P.2.2 f).fac

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h
  exact factorMono _ _ h.2⟩

end GapFunctorialFactors.Proofs
