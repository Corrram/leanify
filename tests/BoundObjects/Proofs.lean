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

end BoundObjects.Proofs
