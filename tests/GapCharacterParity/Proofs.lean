import GapCharacterParity.Article

namespace GapCharacterParity.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨m,c⟩
  exact ⟨fun h => h.not_even,fun h => c.even_or_odd.resolve_left h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨m,c,x⟩
  exact fun h => DirichletCharacter.Odd.eval_neg c x h⟩

end GapCharacterParity.Proofs
