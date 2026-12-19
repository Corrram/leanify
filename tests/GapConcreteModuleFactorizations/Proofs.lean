import GapConcreteModuleFactorizations.Article

namespace GapConcreteModuleFactorizations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,N,f⟩
  exact (ModuleCat.monoFactorisation f).fac⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,N,f,s⟩
  exact (ModuleCat.isImage f).lift_fac s⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,M,N,f⟩
  exact map_zero _⟩

end GapConcreteModuleFactorizations.Proofs
