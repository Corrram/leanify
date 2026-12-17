import GapPathJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapPathJC1.Proofs
open GapPathJC1 Leanify.Types

-- q5comp
theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; rintro V _ x y z ⟨a, b, p⟩ ⟨rfl, rfl⟩ ⟨c, d, q⟩ ⟨hc, rfl⟩ _ _ _ _; exact hc.symm, by
  unfold claim0; rintro V _ x y z ⟨a, b, p⟩ ⟨rfl, rfl⟩ ⟨c, d, q⟩ ⟨hc, rfl⟩ _ rfl _ rfl; have h : b = c := hc.symm; subst h; rw [dite_eq_left rfl]; simp [Quiver.Path.length_comp]⟩

-- q5ends
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro V _ x y z ⟨a, b, p⟩ ⟨rfl, rfl⟩ ⟨c, d, q⟩ ⟨hc, rfl⟩; exact hc.symm, by
  unfold claim1; rintro V _ x y z ⟨a, b, p⟩ ⟨rfl, rfl⟩ ⟨c, d, q⟩ ⟨hc, rfl⟩; have h : b = c := hc.symm; subst h; simp [JCQuiverPathCompOf]⟩

-- q5trivial
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro V _ x ⟨a, b, p⟩ ⟨rfl, h⟩ hl; dsimp at h; subst h; have := Quiver.Path.eq_nil_of_length_zero p (by simpa using hl); simp [this]⟩

-- q5vertices
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro V _ ⟨a, b, p⟩ _ rfl; simp⟩

-- q5map
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro V _ W _ F ⟨a, b, p⟩
  have : ∀ {a b : V} (p : Quiver.Path a b), (F.mapPath p).length = p.length := by intro a b p; induction p <;> simp_all [Prefunctor.mapPath]
  exact_mod_cast this p⟩

-- q5weight
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; rintro V _ M _ x y z w ⟨a, b, p⟩ ⟨rfl, rfl⟩ ⟨c, d, q⟩ ⟨hc, rfl⟩ _ rfl _ rfl r hr; exact hc.symm, by
  unfold claim5; rintro V _ M _ x y z w ⟨a, b, p⟩ ⟨rfl, rfl⟩ ⟨c, d, q⟩ ⟨hc, rfl⟩ _ rfl _ rfl r hr rfl; have h : b = c := hc.symm; subst h; clear hr; rw [dite_eq_left rfl]; exact Quiver.Path.weightOfEPs_comp w p q⟩

-- q5addweight
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; rintro V _ M _ x y z w ⟨a, b, p⟩ ⟨rfl, rfl⟩ ⟨c, d, q⟩ ⟨hc, rfl⟩ _ rfl _ rfl r hr; exact hc.symm, by
  unfold claim6; rintro V _ M _ x y z w ⟨a, b, p⟩ ⟨rfl, rfl⟩ ⟨c, d, q⟩ ⟨hc, rfl⟩ _ rfl _ rfl r hr rfl; have h : b = c := hc.symm; subst h; clear hr; rw [dite_eq_left rfl]; exact Quiver.Path.addWeightOfEPs_comp w p q⟩

end GapPathJC1.Proofs
