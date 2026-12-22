import GapUnblockJB450.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB450.Proofs
open GapUnblockJB450 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact UpperHalfPlane.denom_ne_zero p.1 p.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact (congrArg (fun z : ℂ => ‖z‖) (UpperHalfPlane.num_neg p.1 p.2)).trans (norm_neg _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact congrArg (fun z : ℂ => ‖z‖) (UpperHalfPlane.denom_J_mul p.1 p.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  rfl⟩

end GapUnblockJB450.Proofs
