import GapUnblockJB1138.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1138.Proofs
open GapUnblockJB1138 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.hY
  let _ := z.hc
  let _ := z.hs
  exact congrArg z.w (stoneCechExtend_stoneCechUnit z.f.continuous z.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  let _ := z.hY
  let _ := z.hc
  let _ := z.hs
  exact preStoneCechExtend_preStoneCechUnit z.f.continuous z.x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  exact ⟨z.s, rfl⟩⟩

end GapUnblockJB1138.Proofs
