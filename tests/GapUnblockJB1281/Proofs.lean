import GapUnblockJB1281.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1281.Proofs
open GapUnblockJB1281 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  let _ := z.red
  let _ := z.irr
  let _ := z.rs
  exact (RootPairing.GeckConstruction.equivRootSystem z.b).indexEquiv.symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  let _ := z.red
  let _ := z.irr
  let _ := z.rs
  exact (RootPairing.GeckConstruction.equivRootSystem z.b).weightEquiv.symm_apply_apply _⟩

end GapUnblockJB1281.Proofs
