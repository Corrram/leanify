import GapArrayRanks.Article

namespace GapArrayRanks.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, d, x⟩
  exact Holor.cprank_upper_bound x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, d, x⟩
  intro h; exact Holor.cprankMax_1 h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, d, n, i, x⟩
  simpa using (Holor.slice_unitVec_mul (j := i.val) i.isLt x)⟩

end GapArrayRanks.Proofs
