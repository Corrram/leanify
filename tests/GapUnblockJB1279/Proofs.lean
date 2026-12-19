import GapUnblockJB1279.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1279.Proofs
open GapUnblockJB1279 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  exact RootPairing.GeckConstruction.ω_mul_ω⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  exact RootPairing.GeckConstruction.ω_mul_h z.i⟩

end GapUnblockJB1279.Proofs
