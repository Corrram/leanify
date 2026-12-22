import GapPartialSchemeCompositions.Article

namespace GapPartialSchemeCompositions.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,S,f,a,b⟩
  exact fun h => h.symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,Z,S,f,g,a,b,c⟩
  exact fun h k => h.trans k⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,Z,S,f,g,e,a,b,c⟩
  exact fun h k => h.trans' k⟩

end GapPartialSchemeCompositions.Proofs
