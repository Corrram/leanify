import GapSparseArrays.Article

namespace GapSparseArrays.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,f⟩
  simp [Finsupp.uncurry_curry]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,f⟩
  simp [Finsupp.curry_uncurry]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,f⟩
  classical
  simp [Finsupp.image_fst_graph]⟩

end GapSparseArrays.Proofs
