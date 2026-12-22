import GapUnblockJB1277.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1277.Proofs
open GapUnblockJB1277 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  exact z.P.polarizationEquiv_apply z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  exact z.P.PolarizationEquiv.symm_apply_apply _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  exact z.P.coroot_eq_polarizationEquiv_apply_root z.i⟩

end GapUnblockJB1277.Proofs
