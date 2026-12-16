import GapCatJD25.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD25.Proofs
open GapCatJD25 Leanify.Types CategoryTheory

theorem idcomonad_terminal (C : Type) [Category.{0} C] : Nonempty (Limits.IsTerminal (Comonad.id C)) := by
  refine ⟨Limits.IsTerminal.ofUniqueHom (fun T => { toNatTrans := T.ε, app_ε := ?_, app_δ := ?_ }) (fun T m => ?_)⟩
  · intro X; exact Category.comp_id _
  · intro X
    change T.ε.app X ≫ 𝟙 _ = T.δ.app X ≫ T.ε.app (T.obj X) ≫ T.ε.app X
    rw [Category.comp_id, T.left_counit_assoc]
  · apply ComonadHom.ext'
    funext X
    exact (Category.comp_id _).symm.trans (m.app_ε X)
/- idcomonad -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _
  exact idcomonad_terminal C⟩
/- idcomonadfun -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ T h
  subst h
  exact (inferInstanceAs (𝟭 C).IsEquivalence)⟩
/- diagequiv -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _
  exact (inferInstanceAs (comonEquiv (C := C)).inverse.IsEquivalence)⟩
/- comonequiv -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _
  exact (inferInstanceAs (comonEquiv (C := C)).functor.IsEquivalence)⟩
/- tocommgrp -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ _ _ _
  exact (inferInstanceAs (Preadditive.commGrpEquivalence (C := C)).functor.IsEquivalence)⟩

end GapCatJD25.Proofs
