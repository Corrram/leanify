import GapUnblockJB1081.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1081.Proofs
open GapUnblockJB1081 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact ((TopCat.Sheaf.pullbackIso (Type) z.e.hom).app z.Y.sheaf).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let h : Topology.IsOpenEmbedding z.e.hom := (TopCat.homeoOfIso z.e).isOpenEmbedding
  exact ((h.sheafPullbackIso (Type)).app z.Y.sheaf).inv_hom_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact (TopCat.Sheaf.pullbackPushforwardAdjunction (Type) z.e.hom).left_triangle_components z.Y.sheaf⟩

end GapUnblockJB1081.Proofs
