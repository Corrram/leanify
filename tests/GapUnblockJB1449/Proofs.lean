import GapUnblockJB1449.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1449.Proofs
open GapUnblockJB1449 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.cg
  let _ := z.tg
  let _ := z.lc
  exact (PontryaginDual.mapHom E E).continuous.continuousAt⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.cg
  let _ := z.tg
  let _ := z.lc
  exact map_mul (PontryaginDual.mapHom E E) _ _⟩

end GapUnblockJB1449.Proofs
