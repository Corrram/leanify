import GapOmegaOrderLimits.Article

namespace GapOmegaOrderLimits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I,F⟩
  intro c i
  exact (ωCPO.HasProducts.isProduct I F).fac c ⟨i⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,g⟩
  intro c
  exact ⟨(ωCPO.HasEqualizers.isEqualizer f g).fac c .zero, (ωCPO.HasEqualizers.isEqualizer f g).fac c .zero⟩⟩

end GapOmegaOrderLimits.Proofs
