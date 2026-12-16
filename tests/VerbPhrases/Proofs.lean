import VerbPhrases.Article

/-! # Proofs of the claims of `article.tex`

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace VerbPhrases.Proofs
open VerbPhrases Leanify.Types CategoryTheory

/- conjugates -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ a b h h'
  exact h h'.symm⟩

/- cusps -/
theorem bounded {f : ℂ → ℂ} (h : JBZeroAtImInftyOf f) : JBBoundedAtImInftyOf f :=
  UpperHalfPlane.IsZeroAtImInfty.isBoundedAtImInfty h
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f h
  exact bounded h⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro f g h
  exact bounded h.1⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro f g h
  exact bounded h.2⟩

/- sites -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ K _ L _ J h e
  exact h.2 (e ▸ h.1)⟩

/- isomorphisms -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ K hK L _ h e
  exact h (e ▸ hK.2)⟩

/- representations -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro G _ K _ V _ _ r g v _ ⟨ρ, e, h⟩
  rw [← e, Representation.isTrivial_def ρ]; rfl⟩

/- curves -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ _ _ K _ _ _ W h h'
  exact h.badReduction.ne h'.goodReduction⟩

/- galois: the fibre functor is why the category is one -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro C _ _ E _ _ _
  obtain ⟨G, -, h⟩ := JDFiberFunctorOf.exists_fiber (C := C) (E := E)
  exact ⟨G, h.some⟩⟩

/- coverings -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro V _ W _ _ F hF
  refine ⟨fun a b => ⟨fun f g => ?_⟩⟩
  exact Prefunctor.IsCovering.map_injective _ hF ((ThinQuiver.out _ _).elim _ _)⟩

/- constants: without the point of `X` this is false -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X Y x y z h
  exact (h (fun _ => z) x).symm⟩

/- triangles -/
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro C _ _ _ _ T hT X Y Z f g ⟨h1, h2⟩; cases h1; cases h2
  exact Pretriangulated.comp_distTriang_mor_zero₁₂ T hT⟩

/- exponents after a bracket -/
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro R _ x y
  ring⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro R _ x y
  ring⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro x y
  ring⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro x y
  ring⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro G _ a b
  group⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro G _ a b
  group⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro R _ f x y h
  rw [h]⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro R _ f x y h
  rw [h]⟩

end VerbPhrases.Proofs
