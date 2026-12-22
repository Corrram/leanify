import GapBaseJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapBaseJC2.Proofs
open GapBaseJC2 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro X M hM 𝓘 h; subst h; exact ⟨M, hM.symm, fun I => Iff.rfl⟩, by
  unfold claim0; intro X M hM 𝓘 h; subst h; rw [dite_eq_left ⟨M, hM.symm, fun I => Iff.rfl⟩]; refine Matroid.ext_indep hM.symm fun I _ => ?_; simp [Matroid.ofExistsMatroid]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro V E G _ h; exact h.toLoopless⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro V E G _ s t h F hF; obtain ⟨h1, h2⟩ := h; subst h1; subst h2; exact hF.isEdgeCut⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X w h; exact h.isReduced⟩

end GapBaseJC2.Proofs
