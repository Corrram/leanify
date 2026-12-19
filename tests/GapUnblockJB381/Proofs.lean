import GapUnblockJB381.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB381.Proofs
open GapUnblockJB381 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact p.2.2.stieltjesFunction_eq⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p a
  exact p.2.2.measure_stieltjesFunction_univ a⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact ProbabilityTheory.measure_condCDF_univ p.2.1⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  let := p.2.2
  exact ProbabilityTheory.integrable_condCDF p.2.1⟩

end GapUnblockJB381.Proofs
