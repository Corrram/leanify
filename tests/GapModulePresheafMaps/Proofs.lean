import GapModulePresheafMaps.Article

namespace GapModulePresheafMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,M,N,f⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,M,N,f⟩
  exact (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage_map f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,M,U⟩
  rfl⟩

end GapModulePresheafMaps.Proofs
