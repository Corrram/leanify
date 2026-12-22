import GapIntegralTraces.Article

namespace GapIntegralTraces.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, h, ⟨ha⟩, ⟨ca⟩, ⟨hb⟩, ⟨cb⟩, ⟨hf⟩, ⟨ht⟩, x, y⟩
  exact map_add (Algebra.intTrace A B) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, B, h, ⟨ha⟩, ⟨ca⟩, ⟨hb⟩, ⟨cb⟩, ⟨hf⟩, ⟨ht⟩, x, y⟩
  exact map_mul (Algebra.intNorm A B) x y⟩

end GapIntegralTraces.Proofs
