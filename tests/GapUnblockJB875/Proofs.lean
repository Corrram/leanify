import GapUnblockJB875.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB875.Proofs
open GapUnblockJB875 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  exact AlgebraicTopology.DoldKan.Compatibility.equivalence₂UnitIso_eq z.b z.u⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  exact AlgebraicTopology.DoldKan.Compatibility.equivalence₂CounitIso_eq z.b z.u⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  exact AlgebraicTopology.DoldKan.Compatibility.equivalenceUnitIso_eq (hF := z.u) (hG := z.v) rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro z
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  exact fun h ↦ AlgebraicTopology.DoldKan.Compatibility.equivalenceCounitIso_eq (hF := z.u) (hG := z.v) (η := z.η) h⟩

end GapUnblockJB875.Proofs
