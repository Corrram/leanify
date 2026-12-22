import GapInjectiveKernelFactorizations.Article

namespace GapInjectiveKernelFactorizations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X, Y, f⟩
  intro h
  exact ⟨CochainComplex.cm5b.fac f, CochainComplex.cm5b.degreewiseEpiWithInjectiveKernel_p X Y⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X, n⟩
  intro h
  infer_instance⟩

end GapInjectiveKernelFactorizations.Proofs
