import GapUnblockJB122.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB122.Proofs
open GapUnblockJB122 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro D
  exact inferInstanceAs (SecondCountableTopology (LightDiagram'.toLightFunctor.obj D).cone.pt)⟩

end GapUnblockJB122.Proofs
