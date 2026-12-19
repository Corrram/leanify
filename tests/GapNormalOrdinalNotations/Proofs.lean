import GapNormalOrdinalNotations.Article

namespace GapNormalOrdinalNotations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,b⟩
  exact ⟨NONote.cmp_compares a b, NONote.repr_opow a b⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨e,n,a,h⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro n
  exact ONote.repr_ofNat n⟩

end GapNormalOrdinalNotations.Proofs
