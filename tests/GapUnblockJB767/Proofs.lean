import GapUnblockJB767.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB767.Proofs
open GapUnblockJB767 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ : Nonempty X := ⟨z.x⟩
  exact z.e.lift_openEmbedding_apply z.hi⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.tx
  let _ := z.ty
  let _ := z.g
  let _ := z.a
  exact z.hf.toPermFiber_injective z.y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact z.d.property⟩

end GapUnblockJB767.Proofs
