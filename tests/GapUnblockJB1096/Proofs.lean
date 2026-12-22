import GapUnblockJB1096.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1096.Proofs
open GapUnblockJB1096 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact congrArg z.w (MeasureTheory.Filtration.natural_eq_comap (β := fun _ => ℝ) z.u z.hu z.n)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact MeasureTheory.measurableSet_filtrationOfSet' z.hs z.n⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ z
  exact MeasureTheory.Filtration.filtrationOfSet_eq_natural (β := fun _ => ℝ) z.hs⟩

end GapUnblockJB1096.Proofs
