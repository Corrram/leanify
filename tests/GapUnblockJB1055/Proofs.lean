import GapUnblockJB1055.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1055.Proofs
open GapUnblockJB1055 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hC
  let _ := z.hL
  exact (z.D.ιInvApp_π (i := z.i) z.U).choose_spec⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.hC
  let _ := z.hL
  exact ⟨z.D.vPullbackConeIsLimit z.i z.j⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.hC
  let _ := z.hL
  exact z.D.ι_isOpenEmbedding z.i⟩

end GapUnblockJB1055.Proofs
