import GapRootCoefficientChanges.Article

namespace GapRootCoefficientChanges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,j,f,g,⟨h⟩⟩
  simp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,j,f,g,⟨h⟩⟩
  simp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,j,f,g,⟨h⟩⟩
  simp⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,S,s,a,T,t,b,j,f,g,⟨h⟩⟩
  simp⟩

end GapRootCoefficientChanges.Proofs
