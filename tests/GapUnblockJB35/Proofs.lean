import GapUnblockJB35.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB35.Proofs
open GapUnblockJB35 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro H _ _ _ _ ⟨V, rfl⟩
  refine ⟨V.symplComp, ?_⟩
  ext y; exact ClosedSubmodule.mem_symplComp_iff⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro H _ _ _ _ ⟨V, rfl⟩ z
  have e : {y : H | ∀ x ∈ (V.toClosedSubmodule : Set H), (Inner.inner ℂ x y : ℂ).im = 0} = (V.symplComp.toClosedSubmodule : Set H) := by
    ext y; exact ClosedSubmodule.mem_symplComp_iff.symm
  rw [e, ← V.symplComp_symplComp_eq]
  nth_rw 1 [V.symplComp_symplComp_eq]
  exact ClosedSubmodule.mem_symplComp_iff.symm⟩

end GapUnblockJB35.Proofs
