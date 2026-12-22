import GapUnblockJB226.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB226.Proofs
open GapUnblockJB226 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro e
  let := e.k
  let := e.l
  let := e.alg
  exact congrArg (fun x => (⟨e.K,x⟩ : JBFieldEmbeddingOf)) (NumberField.ComplexEmbedding.Extension.comp_eq e.f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ x
  classical
  exact neg_neg x⟩

end GapUnblockJB226.Proofs
