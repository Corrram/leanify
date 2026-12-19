import GapUnblockJB1842.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1842.Proofs
open GapUnblockJB1842 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact (OrderHom.mk z.f z.h).map_lfp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact fun _ h => (OrderHom.mk z.f z.h).lfp_le h⟩

end GapUnblockJB1842.Proofs
