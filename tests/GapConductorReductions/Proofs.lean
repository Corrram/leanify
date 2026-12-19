import GapConductorReductions.Article

namespace GapConductorReductions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,d,c,h⟩
  exact h.eq_changeLevel⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,c⟩
  exact c.conductor_mem_conductorSet⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨n,m,c,d⟩
  exact ⟨c.primitive_mul_isPrimitive d, DirichletCharacter.conductor_dvd_level _⟩⟩

end GapConductorReductions.Proofs
