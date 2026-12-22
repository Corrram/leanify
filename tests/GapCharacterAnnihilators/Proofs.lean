import GapCharacterAnnihilators.Article

namespace GapCharacterAnnihilators.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,c,H⟩
  exact DirichletCharacter.mem_annihilator_iff⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,c,d⟩
  exact fun h => (DirichletCharacter.subgroupOfCoprimeConductor d).inv_mem h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨n,c⟩
  exact DirichletCharacter.mem_subgroupOfPrimitiveMapToOne_iff _ _⟩

end GapCharacterAnnihilators.Proofs
