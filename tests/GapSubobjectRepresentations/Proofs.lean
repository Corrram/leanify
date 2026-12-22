import GapSubobjectRepresentations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSubobjectRepresentations.Proofs
open GapSubobjectRepresentations Leanify.Types CategoryTheory

theorem universalMono {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPullbacks C]
    (R : JFIDSubOf C) : Mono (JFIDUniversalOf R) :=
  inferInstanceAs (Mono R.2.Ω₀.arrow)
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply universalMono⟩

end GapSubobjectRepresentations.Proofs
