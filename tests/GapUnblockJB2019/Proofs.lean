import GapUnblockJB2019.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2019.Proofs
open GapUnblockJB2019 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact fun _ h => z.f.exists_map_eq_of_map_le' h⟩

end GapUnblockJB2019.Proofs
