import GapPointedSimplexProductFace.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPointedSimplexProductFace.Proofs
open GapPointedSimplexProductFace Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C S
  exact fun a => (S.t a).δ_succ_castSucc_map⟩

end GapPointedSimplexProductFace.Proofs
