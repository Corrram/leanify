import GapKahlerDifferentialFactorizations.Article

namespace GapKahlerDifferentialFactorizations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,f,x,y⟩
  exact (CommRingCat.KaehlerDifferential.D f).d_add x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,f,M,D,x⟩
  exact D.desc_d x⟩

end GapKahlerDifferentialFactorizations.Proofs
