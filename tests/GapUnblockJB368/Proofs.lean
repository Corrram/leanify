import GapUnblockJB368.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB368.Proofs
open GapUnblockJB368 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact congrArg (Sigma.mk p.1) ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (p.1+1) => E) ℝ).symm_apply_apply p.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  exact congrArg (Sigma.mk p.1) ((continuousMultilinearCurryRightEquiv ℝ (fun _ : Fin (p.1+1) => E) ℝ).symm_apply_apply p.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  exact congrArg (fun (f : ContinuousMultilinearMap ℝ (fun _ : Fin p.1 ⊕ Fin p.2.1 => E) ℝ) => (⟨p.1,p.2.1,f⟩ : JBTwoBlockFormOf E)) ((ContinuousMultilinearMap.currySumEquiv ℝ (Fin p.1) (Fin p.2.1) E ℝ).symm_apply_apply p.2.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ p
  exact (ContinuousMultilinearMap.currySumEquiv ℝ (Fin p.1) (Fin p.2.1) E ℝ).norm_map p.2.2⟩

end GapUnblockJB368.Proofs
