import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import GapSiteModuleSheaves.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSiteModuleSheaves.Proofs
open GapSiteModuleSheaves Leanify.Types CategoryTheory

/-- The bundled Mathlib object has the given modules and restriction maps. -/
noncomputable def bundled {C : Type} [Leanify.Types.SmallCategory C] (J : LZGrothendieckTopologyOf C)
    (M : JFPresheafModulesOf Cᵒᵖ) (h : JFSiteModuleSheafOf M J) :
    SheafOfModules.{0} (⟨M.1, h.1⟩ : Sheaf J RingCat.{0}) :=
  ⟨(PresheafOfModules.pushforward₀ (opOp C) _).obj M.2, h.2⟩

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0
  intros
  assumption, by
  unfold claim0
  intro C _ J R S α M hM h
  obtain ⟨S', M'⟩ := M
  change S' = S at hM
  subst S
  rw [dite_eq_left rfl]
  exact ⟨h.1, h.2.2⟩⟩

end GapSiteModuleSheaves.Proofs
