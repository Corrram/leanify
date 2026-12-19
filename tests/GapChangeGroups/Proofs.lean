import GapChangeGroups.Article

namespace GapChangeGroups.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G, H, f, n, X, Y, φ⟩
  exact (groupCohomology.resNatTrans R f n).naturality φ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G, H, f, n, X, Y, φ⟩
  exact (groupHomology.coresNatTrans R f n).naturality φ⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, G, S, ⟨h⟩, n, X, Y, φ⟩
  exact (groupCohomology.infNatTrans R S n).naturality φ⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R, G, S, ⟨h⟩, n, X, Y, φ⟩
  exact (groupHomology.coinfNatTrans R S n).naturality φ⟩

end GapChangeGroups.Proofs
