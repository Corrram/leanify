import GapPartialConvergence.Article

namespace GapPartialConvergence.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, Y, f, s, t⟩ h
  exact Filter.ptendsto_of_ptendsto' (f := f) (l₁ := s) (l₂ := t) h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, Y, f, s, t⟩ h
  exact (Filter.ptendsto_iff_rtendsto s t f).mp h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X, Y, f, s, t⟩ h
  exact h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨X, Y, f, s, t⟩ h
  exact (Filter.rtendsto_iff_le_rcomap f s t).mp h⟩

end GapPartialConvergence.Proofs
