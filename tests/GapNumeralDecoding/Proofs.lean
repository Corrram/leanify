import GapNumeralDecoding.Article

namespace GapNumeralDecoding.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro n
  exact (Computability.encodingNatBool).decode_encode n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro n
  exact (Computability.unaryEncodingNat).decode_encode n⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X, w⟩
  exact (Computability.encodingList X).decode_encode w⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨n, m⟩
  exact (Computability.encodingProd Computability.encodingNatBool Computability.unaryEncodingNat).decode_encode (n, m)⟩

end GapNumeralDecoding.Proofs
