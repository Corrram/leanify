import GapIncidJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapIncidJC1.Proofs
open GapIncidJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ R _ f x y h; exact IncidenceAlgebra.apply_eq_zero_of_not_le h f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X _ R _ f x y ⟨h, rfl⟩; classical exact IncidenceAlgebra.zeta_of_le h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X _ R _ f x y ⟨rfl, rfl⟩; simp [IncidenceAlgebra.lambda]⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X _ _ R _ f x rfl; classical exact IncidenceAlgebra.mu_self _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X _ _ R _ f g h x y hn ⟨rfl, rfl, rfl⟩
  classical
  rw [IncidenceAlgebra.mu_mul_zeta]; simp [hn]⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X _ _ R _ f g ⟨rfl, rfl⟩
  classical
  rw [IncidenceAlgebra.mu_mul_zeta, IncidenceAlgebra.zeta_mul_mu]⟩

end GapIncidJC1.Proofs
