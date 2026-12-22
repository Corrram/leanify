import GapUnblockJB1231.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1231.Proofs
open GapUnblockJB1231 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.fd
  exact map_zero (z.D.difference z.C z.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.fd
  exact map_add (z.D.difference z.C z.x) _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff⟩

end GapUnblockJB1231.Proofs
