import GapOrdCatJC5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapOrdCatJC5.Proofs
open GapOrdCatJC5 Leanify.Types

-- a4isoFinPartOrd
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X Y g M _ _ N _ _ f ⟨⟨φ, rfl, h⟩, _⟩; cases h; let := Fintype.ofFinite M; let := Fintype.ofFinite N; exact CategoryTheory.ConcreteCategory.bijective_of_isIso (FinPartOrd.ofHom φ)⟩

-- a4objFinPartOrd
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X Y g M _ _ N _ _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

-- a4isoFinBddDistLat
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X Y g M _ _ _ N _ _ _ f ⟨φ, rfl, h⟩; cases h; let := Fintype.ofFinite M; let := Fintype.ofFinite N
  refine ⟨fun _ => CategoryTheory.ConcreteCategory.bijective_of_isIso (FinBddDistLat.ofHom φ), fun h => ?_⟩
  let e : M ≃o N := ⟨Equiv.ofBijective φ h, by intro a b; change φ a ≤ φ b ↔ _; rw [← inf_eq_left, ← map_inf, h.1.eq_iff, inf_eq_left]⟩
  have k : FinBddDistLat.ofHom φ = (FinBddDistLat.Iso.mk (α := FinBddDistLat.of M) (β := FinBddDistLat.of N) e).hom := by ext; rfl
  rw [k]; infer_instance⟩

-- a4objFinBddDistLat
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X Y g M _ _ _ N _ _ _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

-- a4isoFinLinOrd
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X Y g M _ _ _ N _ _ _ f ⟨φ, rfl, h⟩; cases h; let := Fintype.ofFinite M; let := Fintype.ofFinite N
  refine ⟨fun _ => CategoryTheory.ConcreteCategory.bijective_of_isIso (NonemptyFinLinOrd.ofHom φ), fun h => ?_⟩
  let e : M ≃o N := ⟨Equiv.ofBijective φ h, ((OrderHomClass.mono φ).strictMono_of_injective h.1).le_iff_le⟩
  have k : NonemptyFinLinOrd.ofHom φ = (NonemptyFinLinOrd.Iso.mk (α := NonemptyFinLinOrd.of M) (β := NonemptyFinLinOrd.of N) e).hom := by ext; rfl
  rw [k]; infer_instance⟩

-- a4objFinLinOrd
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X Y g M _ _ _ N _ _ _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

end GapOrdCatJC5.Proofs
