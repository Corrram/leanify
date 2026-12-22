import GapLucasUnitPowers.Article

namespace GapLucasUnitPowers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,n⟩
  exact map_pow (Units.coeHom (LucasLehmer.X (LucasLehmer.q p))) (LucasLehmer.ωUnit p) n⟩

end GapLucasUnitPowers.Proofs
