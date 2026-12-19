import GapArchimedeanRepresentatives.Article

namespace GapArchimedeanRepresentatives.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,x⟩
  exact (NumberField.InfinitePlace.mkReal (K := R)).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,f⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,⟨g⟩,x⟩
  exact (NumberField.InfinitePlace.orbitRelEquiv (k := R) (K := S)).apply_symm_apply x⟩

end GapArchimedeanRepresentatives.Proofs
