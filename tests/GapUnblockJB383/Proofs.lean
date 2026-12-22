import GapUnblockJB383.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB383.Proofs
open GapUnblockJB383 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  let : Fact (Module.finrank ℝ E = p.n + 1) := ⟨p.dim⟩
  exact stereographic'_target (n := p.n) p.pole⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  let : Fact (Module.finrank ℝ E = p.n + 1) := ⟨p.dim⟩
  exact stereographic'_source (n := p.n) p.pole⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  let : Fact (Module.finrank ℝ E = p.n + 1) := ⟨p.dim⟩
  exact injective_mvfderiv_subtypeVal_sphere (n := p.n) p.pole⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ p
  let : Fact (Module.finrank ℝ E = p.n + 1) := ⟨p.dim⟩
  exact range_mvfderiv_subtypeVal (n := p.n) p.pole⟩

end GapUnblockJB383.Proofs
