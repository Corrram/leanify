import GapUnblockJB448.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB448.Proofs
open GapUnblockJB448 Leanify.Types

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] JBGeckBaseOf.ring JBGeckBaseOf.dom JBGeckBaseOf.zero JBGeckBaseOf.cryst
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact inferInstanceAs (IsLieAbelian (RootPairing.GeckConstruction.cartanSubalgebra' p.b))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p j
  simp [RootPairing.GeckConstruction.u]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact RootPairing.GeckConstruction.ωConjLieSubmodule_eq_top_iff p.2⟩

end GapUnblockJB448.Proofs
