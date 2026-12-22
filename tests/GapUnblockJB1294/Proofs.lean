import GapUnblockJB1294.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1294.Proofs
open GapUnblockJB1294 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.ag
  let _ := z.nz
  dsimp only [Leanify.Types.JBModularBasisValueOf, Leanify.Types.JBModularBasisBaseOf]
  rw [ModN.basis_apply_eq_mkQ]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.ag
  let _ := z.nz
  exact ModN.basis_apply_eq_mkQ z.b z.i⟩

end GapUnblockJB1294.Proofs
