import GapDeviceVA2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes (or about a scheme of Mathlib), so its
statement is Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVA2.Proofs
open GapDeviceVA2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ _ S _ _ f _ hs x
  split_ifs with h
  · have e := Classical.choose_spec h
    apply (Classical.choose h).injective
    rw [RingEquiv.apply_symm_apply, show (Classical.choose h) _ = f _ from congrFun e _, hs,
      ← congrFun e, RingEquiv.apply_symm_apply]
  · simp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ _ _ _ _ _ _ h ⟨ψ, e⟩; subst e; exact map_zero ψ⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro G _ H _ X _ Y _ φ f g x ⟨ψ, e⟩; subst e; exact ψ.map_smul' g x⟩

end GapDeviceVA2.Proofs
