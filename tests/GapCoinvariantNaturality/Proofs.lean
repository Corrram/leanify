import GapCoinvariantNaturality.Article

namespace GapCoinvariantNaturality.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G, V, W, f⟩
  exact (Rep.coinvariantsMk R G).naturality f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G, H, B, C, φ, V, f⟩
  exact (Rep.coinvariantsTensorIndNatIso φ V).hom.naturality f⟩

end GapCoinvariantNaturality.Proofs
