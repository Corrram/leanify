import GapUnblockJB1743.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1743.Proofs
open GapUnblockJB1743 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  have h := ContDiffMapSupportedIn.monoLM_apply ℝ (n₂ := ⊤) (K₂ := z.L) z.f
  simp only [le_rfl, z.h, and_self, ite_true] at h
  exact congrFun h z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact (ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ z.B z.sum z.smul z.estimate).continuous⟩

end GapUnblockJB1743.Proofs
