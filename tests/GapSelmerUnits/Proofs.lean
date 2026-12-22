import GapSelmerUnits.Article

namespace GapSelmerUnits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, ⟨hd⟩, n, ⟨hn⟩, x, y⟩
  exact map_mul (IsDedekindDomain.selmerGroup.fromUnit (R := R) (K := FractionRing R) (n := n)) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, ⟨hd⟩, n, ⟨hn⟩⟩
  exact IsDedekindDomain.selmerGroup.fromUnitLift_injective (R := R) (K := FractionRing R) (n := n)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, ⟨hd⟩, n, ⟨hn⟩, x⟩
  exact (IsDedekindDomain.selmerGroup.fromUnit (R := R) (K := FractionRing R) (n := n) x).property⟩

end GapSelmerUnits.Proofs
