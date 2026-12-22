import GapCompositeDecoding.Article

namespace GapCompositeDecoding.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, e, x⟩
  exact Encodable.encodek x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, e, x⟩
  exact Encodable.encodek x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X, Y, e, f, x⟩
  exact Encodable.encodek x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨X, Y, e, f, x⟩
  exact Encodable.encodek x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨X, P, e, d, x⟩
  exact Encodable.encodek x⟩

end GapCompositeDecoding.Proofs
