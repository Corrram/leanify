import GapUnblockJB466.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB466.Proofs
open GapUnblockJB466 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact congrArg (fun x => (⟨p.1,x⟩ : JBIUnitOf)) (Complex.lift.symm_apply_apply p.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact congrArg (fun x => (⟨p.1,x⟩ : JBComplexLiftOf)) (Complex.lift.apply_symm_apply p.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  simp only [Complex.coe_basisOneI_repr]
  rfl⟩

end GapUnblockJB466.Proofs
