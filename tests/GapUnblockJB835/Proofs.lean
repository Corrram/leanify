import GapUnblockJB835.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB835.Proofs
open GapUnblockJB835 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) (Leanify.Types.JBOpenTestMapOf z) le_top⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact TestFunction.lineDerivCLM_apply_of_le (𝕜 := ℝ) (f := (Leanify.Types.JBOpenTestMapOf z)) (k := ⊤) le_top⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ z
  exact TestFunction.integralAgainstBilinCLM_eq_integral (B := z.B) (f := (Leanify.Types.JBOpenTestMapOf z)) z.hi⟩

end GapUnblockJB835.Proofs
