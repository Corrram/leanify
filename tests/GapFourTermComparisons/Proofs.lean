import GapFourTermComparisons.Article

namespace GapFourTermComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, n, S, i, ⟨h⟩, ⟨p⟩⟩
  exact ⟨rfl, (h.cokerIsoKer i p).hom_inv_id⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, n, S, i, ⟨h⟩, ⟨p⟩⟩
  exact ⟨rfl, (h.opcyclesIsoCycles i p).hom_inv_id⟩⟩

end GapFourTermComparisons.Proofs
