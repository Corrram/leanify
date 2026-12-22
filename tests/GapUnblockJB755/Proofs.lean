import GapUnblockJB755.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB755.Proofs
open GapUnblockJB755 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact z.hp.continuous_of_isBounded z.hp z.f z.h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let _ := p.k
  let _ := p.l
  let _ := p.a
  exact p.b.norm_extends p.h p.x⟩

end GapUnblockJB755.Proofs
