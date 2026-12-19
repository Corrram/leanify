import GapFilterGermHomomorphisms.Article

namespace GapFilterGermHomomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,l,f,g⟩
  exact ⟨map_add (Filter.Germ.coeRingHom l) f g, map_mul (Filter.Germ.coeRingHom l) f g⟩⟩

end GapFilterGermHomomorphisms.Proofs
