import BoundObjects.Article

/-! # Proofs of the claims of `article.tex`

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace BoundObjects.Proofs
open BoundObjects Leanify.Types CategoryTheory

/- coverings -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro V _ W _ _ F hF
  refine ⟨fun a b => ⟨fun f g => ?_⟩⟩
  exact Prefunctor.IsCovering.map_injective _ hF ((ThinQuiver.out _ _).elim _ _)⟩

/- constants: without the point of `X` this is false -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X Y x y z h
  exact (h (fun _ => z) x).symm⟩

/- galois: the fibre functor is why the category is one -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ E _ _ _
  obtain ⟨G, -, h⟩ := JDFiberFunctorOf.exists_fiber (C := C) (E := E)
  exact ⟨G, h.some⟩⟩

/- triangles -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ _ _ _ T hT X Y Z f g ⟨h1, h2⟩; cases h1; cases h2
  exact Pretriangulated.comp_distTriang_mor_zero₁₂ T hT⟩

/- exponents after a bracket -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ x y
  ring⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ x y
  ring⟩

/- numbers -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro x y
  ring⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro x y
  ring⟩

/- inverses -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro G _ a b
  group⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro G _ a b
  group⟩

/- values -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ f x y h
  rw [h]⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro R _ f x y h
  rw [h]⟩

end BoundObjects.Proofs
