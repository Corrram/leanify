import GapSortJF15.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF15.Proofs
open GapSortJF15 Leanify.Types CategoryTheory

/- schemejoint -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro W; exact (inferInstance : AlgebraicGeometry.Scheme.JointlySurjective (AlgebraicGeometry.Scheme.precoverage (JFMorPropertyOf (C := LZSchemeOf) W)))⟩
/- schemeqcjoint -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro W; exact ⟨fun R h x => AlgebraicGeometry.Scheme.JointlySurjective.exists_eq (K := AlgebraicGeometry.Scheme.precoverage (JFMorPropertyOf (C := LZSchemeOf) W)) R h.2 x⟩⟩
/- zariskisub -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; subst_vars; exact inferInstanceAs (CategoryTheory.GrothendieckTopology.Subcanonical _)⟩
/- setsmono -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; have := h; exact inferInstanceAs (Mono _)⟩
/- settopology -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro J hJ K hK; subst hJ hK
  have key : CategoryTheory.typesGrothendieckTopology.{0} = CategoryTheory.Types.jointlySurjectivePrecoverage.{0}.toGrothendieck := by
    refine le_antisymm (fun X S hS => ?_) (CategoryTheory.Precoverage.toGrothendieck_le_iff_le_toPrecoverage.2 fun X R hR x => ?_)
    · rw [← CategoryTheory.Sieve.generate_sieve S]
      exact CategoryTheory.Precoverage.generate_mem_toGrothendieck fun x => ⟨_, _, hS x, PUnit.unit, rfl⟩
    · obtain ⟨Y, g, hg, y, hy⟩ := hR x
      exact ⟨Y, ↾fun _ => y, g, hg, by ext; exact hy⟩
  with_unfolding_all exact key⟩
/- glued -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; have := h.2; exact inferInstanceAs (AlgebraicGeometry.Scheme.IsSeparated _)⟩

end GapSortJF15.Proofs
