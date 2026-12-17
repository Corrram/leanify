import GapLocallyDiscreteLift.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocallyDiscreteLift.Proofs
open GapLocallyDiscreteLift Leanify.Types CategoryTheory

theorem discreteFaithful {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    (L : JFBiDiscreteOf C D) : JFBiDiscreteFaithfulOf L := by
  intro X Y
  constructor
  intro f g
  exact fun _ _ _ => Subsingleton.elim _ _

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply discreteFaithful⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  subst_vars
  rfl⟩

end GapLocallyDiscreteLift.Proofs
