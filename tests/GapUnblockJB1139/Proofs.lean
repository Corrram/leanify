import GapUnblockJB1139.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1139.Proofs
open GapUnblockJB1139 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.hY
  let _ := z.hc
  let _ := z.hs
  exact continuous_preStoneCechExtend z.f.continuous⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  let _ := z.hY
  let _ := z.hc
  let _ := z.hs
  exact continuous_stoneCechExtend z.f.continuous⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  let _ := z.hY
  let _ := z.hc
  let _ := z.hs
  exact stoneCechExtend_extends z.f.continuous⟩

end GapUnblockJB1139.Proofs
