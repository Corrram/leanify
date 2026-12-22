import GapUnblockJB1242.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1242.Proofs
open GapUnblockJB1242 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ z
  let _ := z.add
  let _ := z.modu
  exact map_smul z.φ z.a (SymmetricPower.tprod K z.f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ z
  let _ := z.add
  let _ := z.modu
  exact SymmetricPower.Rel.perm z.e z.f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ z
  let _ := z.add
  let _ := z.modu
  exact SymmetricPower.tprod_equiv z.e z.f⟩

end GapUnblockJB1242.Proofs
