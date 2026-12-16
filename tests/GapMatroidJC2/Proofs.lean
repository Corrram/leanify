import GapMatroidJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapMatroidJC2.Proofs
open GapMatroidJC2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X M hM C hC A h; exact hC.dep.superset h (by rw [hM]; exact Set.subset_univ _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X M hM B hB; exact hB.spanning⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X M hM B hB; have := hB.compl_isBase_dual.indep; rw [hM, ← Set.compl_eq_univ_sdiff] at this; exact this⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X M hM A h; exact M.isRkFinite_of_finite h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X M hM N hN e h; subst h; exact Matroid.dual_isColoop_iff_isLoop⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X M hM F hF; exact hF.loops_subset⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X M hM; exact Matroid.dual_coloops⟩

end GapMatroidJC2.Proofs
