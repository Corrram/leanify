import GapUnblockJB1195.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1195.Proofs
open GapUnblockJB1195 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.hG
  let _ := z.act
  exact z.mul.mean_univ_eq_one⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  let _ := z.hG
  let _ := z.act
  exact z.mul.mean_union_eq_add_of_disjoint z.s z.t z.ht z.disj⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  let _ := z.hA
  let _ := z.trans
  exact z.add.mean_union_eq_add_of_disjoint z.s z.t z.ht z.disj⟩

end GapUnblockJB1195.Proofs
