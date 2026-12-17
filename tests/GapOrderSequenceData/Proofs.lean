import GapOrderSequenceData.Article

namespace GapOrderSequenceData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X _ C A h x hx y hy
  exact C.comparable ⟨x, (h x).mp hx⟩ ⟨y, (h y).mp hy⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X _ s x rfl y rfl
  exact s.monotone (Nat.zero_le 1)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ u
  exact neg_neg u⟩

end GapOrderSequenceData.Proofs
