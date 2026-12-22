import GapUnblockJB1290.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1290.Proofs
open GapUnblockJB1290 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  let _ := z.cr
  let _ := z.red
  simp [RootPairing.Base.mk']⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  let _ := z.cr
  let _ := z.red
  exact (RootPairing.Base.mk' z.P z.s z.li z.hs).linearIndepOn_root⟩

end GapUnblockJB1290.Proofs
