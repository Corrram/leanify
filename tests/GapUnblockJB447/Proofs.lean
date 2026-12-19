import GapUnblockJB447.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB447.Proofs
open GapUnblockJB447 Leanify.Types

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] JBGeckBaseOf.ring JBGeckBaseOf.dom JBGeckBaseOf.zero JBGeckBaseOf.cryst
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact RootPairing.GeckConstruction.h_mem_lieAlgebra p.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact RootPairing.GeckConstruction.e_mem_lieAlgebra p.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact RootPairing.GeckConstruction.f_mem_lieAlgebra p.2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  rfl⟩

end GapUnblockJB447.Proofs
