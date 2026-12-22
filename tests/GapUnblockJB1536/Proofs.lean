import GapUnblockJB1536.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1536.Proofs
open GapUnblockJB1536 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.tb
  let _ := z.ne
  let _ := z.ni
  let _ := z.ti
  let _ := z.di
  let e := IsOpen.trivializationDiscrete (f := z.f) z.U z.V z.op z.test z.inj z.surj z.disj z.cover
  exact e.open_source⟩

end GapUnblockJB1536.Proofs
