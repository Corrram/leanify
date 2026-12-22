import GapUnblockJB1545.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1545.Proofs
open GapUnblockJB1545 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.comp
  let _ := z.t2
  exact (Profinite.profiniteToCompHausEffectivePresentation (CompHaus.of E)).effectiveEpi⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.comp
  let _ := z.t2
  exact ((CompHaus.effectiveEpi_tfae _).out 1 3).mp (Profinite.profiniteToCompHausEffectivePresentation (CompHaus.of E)).effectiveEpi⟩

end GapUnblockJB1545.Proofs
