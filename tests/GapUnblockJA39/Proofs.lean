import GapUnblockJA39.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA39.Proofs
open GapUnblockJA39 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro R _ M _ _ _ N _ _ _ f ⟨hb, hl⟩; exact CommRing.Pic.mk_eq_mk_iff.2 ⟨LinearEquiv.ofBijective (hl.mk' f) hb⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro R _ M _ _ _ N _ _ _ c ⟨h1, h2⟩
  obtain ⟨e⟩ := CommRing.Pic.mk_eq_mk_iff.1 (h1.symm.trans h2); exact ⟨e, e.bijective, e.toLinearMap.isLinear⟩⟩

end GapUnblockJA39.Proofs
