import GapTateConstruction.Article

namespace GapTateConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G, t, M⟩
  exact tateComplex_d_neg_one M⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G, t, X, Y, φ⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, G, t, S, ⟨h⟩, n⟩
  exact TateCohomology.map_δ h n⟩

end GapTateConstruction.Proofs
