import GapSortJF84.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF84.Proofs
open GapSortJF84 Leanify.Types CategoryTheory AlgebraicGeometry

/- presieveeffective -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ X R hR; exact Iff.rfl⟩
/- regulareffective -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ X R hR h; obtain ⟨_, R⟩ := R; replace hR := hR.symm; subst hR; obtain ⟨Y, f, h, hf⟩ := CategoryTheory.Presieve.regular.single_epi (self := h); rw [CategoryTheory.Presieve.ofArrows_pUnit] at h; show CategoryTheory.Presieve.EffectiveEpimorphic R; have h : R = CategoryTheory.Presieve.singleton f := h; rw [h]; exact (CategoryTheory.Sieve.effectiveEpimorphic_singleton f).2 hf⟩
/- presievesink -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ X R hR; exact congrArg (fun P => Sigma.mk R.1 (CategoryTheory.Sieve.generate P)) (CategoryTheory.Presieve.presieve₀_preZeroHypercover R.2)⟩
/- finerpresieves -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ X R hR T hT S hS h; subst h; obtain ⟨_, R⟩ := R; replace hR := hR.symm; subst hR; obtain ⟨_, T⟩ := T; replace hT := hT.symm; subst hT; exact ⟨fun ⟨_, h⟩ => ⟨rfl, (CategoryTheory.Sieve.generate_le_iff _ _).2 h⟩, fun ⟨_, h⟩ => ⟨rfl, (CategoryTheory.Sieve.generate_le_iff _ _).1 h⟩⟩⟩
/- emptysink -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ X S hS; obtain ⟨_, S⟩ := S; replace hS := hS.symm; subst hS; exact ⟨rfl, (CategoryTheory.Sieve.generate_le_iff _ _).2 (by rintro _ _ ⟨⟨⟩⟩)⟩⟩
/- principalsieve -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ X Y f S hS; obtain ⟨_, S⟩ := S; replace hS := hS.symm; subst hS; exact ⟨fun ⟨_, h⟩ => ⟨rfl, h _ ⟨𝟙 _, CategoryTheory.Category.id_comp _⟩⟩, fun ⟨_, h⟩ => ⟨rfl, by rintro Z _ ⟨e, rfl⟩; exact S.downward_closed h e⟩⟩⟩
/- twomorphisms -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ X Y f Z g S hS; obtain ⟨_, S⟩ := S; replace hS := hS.symm; subst hS; constructor
  · rintro ⟨_, h⟩; exact ⟨⟨rfl, h _ (CategoryTheory.Sieve.ofArrows_mk _ _ CategoryTheory.Limits.WalkingPair.left)⟩, ⟨rfl, h _ (CategoryTheory.Sieve.ofArrows_mk _ _ CategoryTheory.Limits.WalkingPair.right)⟩⟩
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨rfl, (CategoryTheory.Sieve.generate_le_iff _ _).2 (CategoryTheory.Presieve.ofArrows_le_iff.2 (by rintro (_ | _); exacts [h1, h2]))⟩⟩

end GapSortJF84.Proofs
