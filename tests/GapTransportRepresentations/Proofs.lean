import GapTransportRepresentations.Article

namespace GapTransportRepresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G, H, f, V, h, k, v⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G, H, f, V, W⟩
  exact (Rep.coinvariantsTensorIndIso f V W).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, G, S, ⟨h⟩, V⟩
  exact groupHomology.H1CoresCoinf_exact V S⟩

end GapTransportRepresentations.Proofs
