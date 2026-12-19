import GapUnblockJB1587.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1587.Proofs
open GapUnblockJB1587 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks z.f).mp z.h z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks z.f).mp z.h⟩

end GapUnblockJB1587.Proofs
