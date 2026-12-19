import GapUnblockJB1051.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1051.Proofs
open GapUnblockJB1051 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hC
  let _ := z.hL
  exact TopCat.Presheaf.stalkPushforward_germ z.C z.f z.F z.V z.x z.hv⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.hC
  let _ := z.hL
  exact TopCat.Presheaf.germ_stalkPullbackInv z.C z.f z.G z.x z.U z.hx⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  let _ := z.hC
  let _ := z.hL
  exact (TopCat.Presheaf.stalkPullbackIso z.C z.f z.G z.x).hom_inv_id⟩

end GapUnblockJB1051.Proofs
