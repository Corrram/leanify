import GapOrdCatJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapOrdCatJC1.Proofs
open GapOrdCatJC1 Leanify.Types

-- a4isoPreord
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X Y g M _ N _ f ⟨⟨φ, rfl, h⟩, _⟩; cases h; exact CategoryTheory.ConcreteCategory.bijective_of_isIso (Preord.ofHom φ)⟩

-- a4objPreord
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

-- a4isoPartOrd
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X Y g M _ N _ f ⟨⟨φ, rfl, h⟩, _⟩; cases h; exact CategoryTheory.ConcreteCategory.bijective_of_isIso (PartOrd.ofHom φ)⟩

-- a4objPartOrd
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

-- a4isoLinOrd
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h
  refine ⟨fun _ => CategoryTheory.ConcreteCategory.bijective_of_isIso (LinOrd.ofHom φ), fun h => ?_⟩
  let e : M ≃o N := ⟨Equiv.ofBijective φ h, ((OrderHomClass.mono φ).strictMono_of_injective h.1).le_iff_le⟩
  have k : LinOrd.ofHom φ = (LinOrd.Iso.mk (α := LinOrd.of M) (β := LinOrd.of N) e).hom := by ext; rfl
  rw [k]; infer_instance⟩

-- a4objLinOrd
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

-- a4isoPartOrdEmb
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h
  refine ⟨fun _ => (CategoryTheory.ConcreteCategory.bijective_of_isIso (PartOrdEmb.ofHom φ)).2, fun h => ?_⟩
  let e : M ≃o N := ⟨Equiv.ofBijective φ ⟨φ.injective, h⟩, φ.le_iff_le⟩
  have k : PartOrdEmb.ofHom φ = (PartOrdEmb.Iso.mk (α := PartOrdEmb.of M) (β := PartOrdEmb.of N) e).hom := by ext; rfl
  rw [k]; infer_instance⟩

-- a4objPartOrdEmb
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro X Y g M _ N _ f ⟨φ, rfl, h⟩; cases h; rfl⟩

end GapOrdCatJC1.Proofs
