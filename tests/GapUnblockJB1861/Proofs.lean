import GapUnblockJB1861.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1861.Proofs
open GapUnblockJB1861 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (RelIso.sumLexCongr (RelIso.mk (r := z.r) (s := z.s) z.e z.h) (RelIso.mk (r := z.r) (s := z.s) z.e z.h)).symm_apply_apply⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact fun _ _ => (RelIso.sumLexCongr (RelIso.mk (r := z.r) (s := z.s) z.e z.h) (RelIso.mk (r := z.r) (s := z.s) z.e z.h)).map_rel_iff⟩

end GapUnblockJB1861.Proofs
