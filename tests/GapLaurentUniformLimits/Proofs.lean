import GapLaurentUniformLimits.Article

namespace GapLaurentUniformLimits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,x⟩
  apply Equiv.apply_symm_apply⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,x,y⟩
  exact map_add (LaurentSeries.extensionAsRingHom K (LaurentSeries.continuous_coe' K)) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K,k,F,⟨h⟩⟩
  intro U hu
  exact LaurentSeries.Cauchy.eventually_mem_nhds h hu⟩

end GapLaurentUniformLimits.Proofs
