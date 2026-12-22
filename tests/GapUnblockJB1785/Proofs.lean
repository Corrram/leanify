import GapUnblockJB1785.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1785.Proofs
open GapUnblockJB1785 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.rs
  let _ := z.cr
  let _ := z.red
  let _ := z.qs
  let _ := z.qc
  let _ := z.qr
  exact (RootPairing.Base.equivOfCartanMatrixEq z.b z.c z.e z.h).coweightEquiv.symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.rs
  let _ := z.cr
  let _ := z.red
  let _ := z.qs
  let _ := z.qc
  let _ := z.qr
  exact (RootPairing.Base.equivOfCartanMatrixEq z.b z.c z.e z.h).bijective_coweightMap⟩

end GapUnblockJB1785.Proofs
