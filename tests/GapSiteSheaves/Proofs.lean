import GapSiteSheaves.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSiteSheaves.Proofs
open GapSiteSheaves Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ A _ J F G α h
  refine ⟨h.1, h.2.1, ?_⟩
  refine Sheaf.Hom.mono_of_presheaf_mono J A _ (h := ?_)
  exact h.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ A _ J F G α h
  refine ⟨h.1, h.2.1, ?_⟩
  refine Sheaf.Hom.epi_of_presheaf_epi J A _ (h := ?_)
  exact h.2.2⟩

end GapSiteSheaves.Proofs
