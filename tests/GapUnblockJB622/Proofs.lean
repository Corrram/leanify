import GapUnblockJB622.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB622.Proofs
open GapUnblockJB622 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  let _ := z.add
  let _ := z.modu
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  let _ := z.add
  let _ := z.modu
  rw [LinearEquiv.dilatransvection.apply, map_add, map_smul, smul_eq_mul, mul_add, mul_one]⟩

end GapUnblockJB622.Proofs
