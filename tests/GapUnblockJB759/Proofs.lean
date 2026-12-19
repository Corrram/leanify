import GapUnblockJB759.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB759.Proofs
open GapUnblockJB759 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.c
  exact z.hs.starAlgHom_id (cfcHomTransfer_id (q := IsStarNormal) z.e z.h z.a z.ha)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.c
  exact z.hq.nonUnitalStarAlgHom_id (cfcₙHomTransfer_id (q := IsStarNormal) z.e z.h z.a z.ha)⟩

end GapUnblockJB759.Proofs
