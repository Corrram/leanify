import GapUnblockJB187.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB187.Proofs
open GapUnblockJB187 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X P
  exact fun _ h => Setoid.nonempty_of_mem_partition P.property h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X p
  exact p.2.2.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro f
  exact fun _ h => f.2.2.2.2.map_rel' h⟩

end GapUnblockJB187.Proofs
