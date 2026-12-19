import GapUnblockJB1863.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1863.Proofs
open GapUnblockJB1863 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact (Prod.Lex.sumLexProdLexDistrib E E E).symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact fun _ => (Prod.Lex.sumLexProdLexDistrib E E E).le_iff_le⟩

end GapUnblockJB1863.Proofs
