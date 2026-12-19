import GapMonochromaticRestrictions.Article

namespace GapMonochromaticRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨m,n,L,C,f⟩
  rintro ⟨c,h⟩
  exact ⟨f c,fun x => congrArg f (h x)⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨m,n,L,C,e⟩
  rintro ⟨c,h⟩
  refine ⟨c,fun x => ?_⟩
  convert h (x ∘ e) using 2
  ext i
  simp⟩

end GapMonochromaticRestrictions.Proofs
