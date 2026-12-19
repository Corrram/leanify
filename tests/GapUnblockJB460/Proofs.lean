import GapUnblockJB460.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB460.Proofs
open GapUnblockJB460 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let _ := p.ck
  exact ProbabilityTheory.Kernel.measurableSet_mutuallySingularSet p.k p.η⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let _ := p.ck
  exact ProbabilityTheory.Kernel.measurableSet_mutuallySingularSetSlice p.k p.η p.a⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  let _ := p.ck
  let _ := p.fk
  let _ := p.fe
  exact ProbabilityTheory.Kernel.measure_mutuallySingularSetSlice p.k p.η p.a⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  let _ := p.ck
  let _ := p.fk
  let _ := p.fe
  exact ProbabilityTheory.Kernel.singularPart_compl_mutuallySingularSetSlice p.k p.η p.a⟩

end GapUnblockJB460.Proofs
