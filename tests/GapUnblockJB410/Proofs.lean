import GapUnblockJB410.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB410.Proofs
open GapUnblockJB410 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  exact congrArg (Sigma.mk p.1) ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin p.1 => E) ℝ ℝ).symm_apply_apply p.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  change (∀ v, p.2.1 v = p.2.2 v) ↔ p.2.1 = p.2.2
  exact ⟨fun h => ContinuousMultilinearMap.ext h, fun h v => by rw [h]⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ p
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro E _ _ p
  exact congrArg (fun x => (⟨p.1,p.2.1,x⟩ : JBMultiFamilyOf E)) ((ContinuousMultilinearMap.piₗᵢ ℝ (fun _ : Fin p.1 => E) (E' := fun _ : Fin p.2.1 => ℝ)).symm_apply_apply p.2.2)⟩

end GapUnblockJB410.Proofs
