import GapTaggedEmbeddingComparisons.Article

namespace GapTaggedEmbeddingComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,x,y⟩
  exact (Function.Embedding.inl (α := A) (β := B)).injective.eq_iff⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,x,y⟩
  exact (Function.Embedding.inr (α := A) (β := B)).injective.eq_iff⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,C,D,f,g,x,y⟩
  exact (Function.Embedding.sumMap f g).injective.eq_iff⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨A,s,t,h,x,y⟩
  exact (Function.Embedding.sumSet h.down).injective.eq_iff⟩

end GapTaggedEmbeddingComparisons.Proofs
