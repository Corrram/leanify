import GapHomotopyCompositionLaws.Article

namespace GapHomotopyCompositionLaws.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,f,g,h,i⟩
  exact (Homotopy.comp h (Homotopy.refl (𝟙 L))).zero i i (by simp)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,K,L,f,g,h,i,j⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,K,L,f,g,i⟩
  rfl⟩

end GapHomotopyCompositionLaws.Proofs
