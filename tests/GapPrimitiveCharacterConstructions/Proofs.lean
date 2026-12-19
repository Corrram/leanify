import GapPrimitiveCharacterConstructions.Article

namespace GapPrimitiveCharacterConstructions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,n,⟨h⟩⟩
  exact (AddChar.primitiveZModChar n K h).prim⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,F,f,t,⟨h⟩⟩
  exact (AddChar.FiniteField.primitiveChar F K h).prim⟩

end GapPrimitiveCharacterConstructions.Proofs
