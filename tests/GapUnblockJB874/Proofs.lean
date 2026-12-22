import GapUnblockJB874.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB874.Proofs
open GapUnblockJB874 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  exact AlgebraicTopology.DoldKan.Compatibility.equivalence₁UnitIso_eq z.u⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  exact AlgebraicTopology.DoldKan.Compatibility.equivalence₁CounitIso_eq z.u⟩

end GapUnblockJB874.Proofs
