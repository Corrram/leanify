import GapDegreewiseUniversalCones.Article

namespace GapDegreewiseUniversalCones.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, J, j, F⟩
  intro h
  exact (HomologicalComplex.isLimitConeOfHasLimitEval F).lift_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, J, j, F⟩
  intro h
  exact (HomologicalComplex.isColimitCoconeOfHasColimitEval F).desc_self⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, J, j, F⟩
  intro s h
  exact (HomologicalComplex.isLimitOfEval F s h).lift_self⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, I, c, J, j, F⟩
  intro s h
  exact (HomologicalComplex.isColimitOfEval F s h).desc_self⟩

end GapDegreewiseUniversalCones.Proofs
