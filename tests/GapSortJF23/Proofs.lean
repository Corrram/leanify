import GapSortJF23.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF23.Proofs
open GapSortJF23 Leanify.Types CategoryTheory

/- trivialcoarsest -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ J K h; subst h; exact (CategoryTheory.GrothendieckTopology.trivial_eq_bot (C := C)).le.trans bot_le⟩
/- discretefinest -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ J; exact le_top.trans (CategoryTheory.GrothendieckTopology.discrete_eq_top (C := C)).ge⟩
/- canonicalfinest -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ J h; have := h; exact CategoryTheory.GrothendieckTopology.le_canonical J⟩
/- canonicalsub -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ J h; subst h; exact (inferInstance : (CategoryTheory.Sheaf.canonicalTopology C).Subcanonical)⟩
/- trivialpoints -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ J h; subst h; have e := CategoryTheory.GrothendieckTopology.trivial_eq_bot (C := C); change CategoryTheory.GrothendieckTopology.HasEnoughPoints.{0} (CategoryTheory.GrothendieckTopology.trivial C); rw [e]; exact inferInstance⟩
/- trivialcoverage -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ J; exact ⟨J.toCoverage, rfl⟩⟩
/- atomicdense -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intro C _ _ J; exact CategoryTheory.GrothendieckTopology.right_ore_of_pullbacks, by
  unfold claim6; intro C _ _ J
  have hr : CategoryTheory.GrothendieckTopology.RightOreCondition C := CategoryTheory.GrothendieckTopology.right_ore_of_pullbacks
  have e : CategoryTheory.GrothendieckTopology.atomic hr = CategoryTheory.GrothendieckTopology.dense := by
    ext X S; constructor
    · rintro ⟨Z, g, hg⟩ Y f
      obtain ⟨W, a, b, hab⟩ := hr f g
      exact ⟨W, a, hab ▸ S.downward_closed hg b⟩
    · intro h; obtain ⟨Z, g, hg⟩ := h (𝟙 X); exact ⟨Z, _, hg⟩
  rw [← e]; exact VDDite (fun J => J = CategoryTheory.GrothendieckTopology.atomic hr) hr rfl⟩
/- finitepretopology -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro C _ _ J; exact ⟨CategoryTheory.Pretopology.finite C, rfl⟩⟩
/- trivialpretopology -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro C _ _ J; exact ⟨CategoryTheory.Pretopology.trivial C, rfl⟩⟩
/- trivialgenerates -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro C _ _ J
  have e : (CategoryTheory.Pretopology.trivial C).toCoverage.toPrecoverage.toGrothendieck = CategoryTheory.GrothendieckTopology.trivial C := by
    rw [CategoryTheory.Coverage.toGrothendieck_toPrecoverage, CategoryTheory.Pretopology.toGrothendieck_toCoverage, CategoryTheory.GrothendieckTopology.trivial_eq_bot]
    exact CategoryTheory.Pretopology.toGrothendieck_bot C
  exact e⟩
/- toppretopology -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro C _ _ J; exact ⟨J.toPretopology, rfl⟩⟩
/- classcoverage -/
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro C _ _ W h; have : (JFMorPropertyOf W).IsStableUnderBaseChange := h; exact ⟨(JFMorPropertyOf W).coverage, rfl⟩⟩
/- classpretopology -/
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro C _ _ W h; have : (JFMorPropertyOf W).IsStableUnderBaseChange := h.1
  have : (JFMorPropertyOf W).IsStableUnderComposition := h.2.1; have : (JFMorPropertyOf W).ContainsIdentities := h.2.2
  have : (JFMorPropertyOf W).IsMultiplicative := ⟨⟩; exact ⟨(JFMorPropertyOf W).pretopology, rfl⟩⟩

end GapSortJF23.Proofs
