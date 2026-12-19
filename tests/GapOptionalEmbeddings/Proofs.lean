import GapOptionalEmbeddings.Article

namespace GapOptionalEmbeddings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, Y, f, a⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, Y, f, b, hb⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X, Y, e, a⟩
  rfl⟩

end GapOptionalEmbeddings.Proofs
