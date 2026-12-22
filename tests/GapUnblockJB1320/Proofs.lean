import GapUnblockJB1320.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1320.Proofs
open GapUnblockJB1320 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  exact TwoSidedIdeal.coe_equivMatrix_symm_apply z.J z.i z.j⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  exact (TwoSidedIdeal.orderIsoMatrix (R := R) (n := z.I)).map_rel_iff⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ z
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  exact (TwoSidedIdeal.equivMatrix (R := R) (n := z.I)).apply_symm_apply _⟩

end GapUnblockJB1320.Proofs
