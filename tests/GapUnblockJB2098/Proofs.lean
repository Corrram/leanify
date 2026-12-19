import GapUnblockJB2098.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2098.Proofs
open GapUnblockJB2098 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact ⟨z.d.f_open _ _,z.d.toSheafedSpaceGlueData.f_open _ _⟩⟩

end GapUnblockJB2098.Proofs
