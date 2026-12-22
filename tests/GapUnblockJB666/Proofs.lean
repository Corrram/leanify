import GapUnblockJB666.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB666.Proofs
open GapUnblockJB666 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ z i
  let _ := z.add
  let _ := z.modu
  exact Module.Basis.equiv'_apply _ _ _ _ _ _ _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ z j
  let _ := z.add
  let _ := z.modu
  exact Module.Basis.equiv'_symm_apply _ _ _ _ _ _ _ _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ z
  rw [Equiv.symm_apply_apply]⟩

end GapUnblockJB666.Proofs
