import GapImagesOfCongruenceAssembly.Article

namespace GapImagesOfCongruenceAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h (D.m (D.S.refl _) D.k) D.k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact D.m (D.S.refl _) D.k⟩

end GapImagesOfCongruenceAssembly.Proofs
