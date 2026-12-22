import GapSnakeColumnCokernelMaps.Article

namespace GapSnakeColumnCokernelMaps.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S⟩
  exact S.h₃τ₁.desc_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,S⟩
  exact S.h₃τ₂.desc_self⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,S⟩
  exact S.h₃τ₃.desc_self⟩

end GapSnakeColumnCokernelMaps.Proofs
