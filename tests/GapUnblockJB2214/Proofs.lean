import GapUnblockJB2214.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2214.Proofs
open GapUnblockJB2214 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact ⟨(z.f z.x).nu_pos_of_prime _ z.hp z.h, (z.f z.x).nu_lt_one_of_prime _ z.hp z.h⟩⟩

end GapUnblockJB2214.Proofs
