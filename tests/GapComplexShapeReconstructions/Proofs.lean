import GapComplexShapeReconstructions.Article

namespace GapComplexShapeReconstructions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I,J,s,t,f,h,w⟩
  exact (ComplexShape.Embedding.mk' s t f h.down w.down).injective_f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I,J,K,s,t,u,e,f,⟨h⟩⟩
  exact h.fromSum_bijective⟩

end GapComplexShapeReconstructions.Proofs
