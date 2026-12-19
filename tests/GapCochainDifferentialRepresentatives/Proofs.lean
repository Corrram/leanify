import GapCochainDifferentialRepresentatives.Article

namespace GapCochainDifferentialRepresentatives.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,n⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,K,n⟩
  rfl⟩

end GapCochainDifferentialRepresentatives.Proofs
