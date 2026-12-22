import GapIdealFilterTorsion.Article

namespace GapIdealFilterTorsion.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨F,L,K⟩
  exact IdealFilter.isTorsionQuot_inter_left_iff⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro F
  constructor
  · exact fun h => h 1
  · rintro ⟨L,hL,h⟩ m
    refine ⟨L,hL,fun a ha => ?_⟩
    have e : a = 0 := by simpa using h a ha
    simp [e]⟩

end GapIdealFilterTorsion.Proofs
