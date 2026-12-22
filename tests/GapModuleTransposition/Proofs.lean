import GapModuleTransposition.Article

namespace GapModuleTransposition.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, Y, f, M, N, g⟩
  exact congrArg (fun h => (⟨X, Y, f, M, N, h⟩ : SheafPullbackArrow)) (((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N).symm_apply_apply g)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, Y, f, M, N, g⟩
  exact congrArg (fun h => (⟨X, Y, f, M, N, h⟩ : SheafPushforwardArrow)) (((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N).apply_symm_apply g)⟩

end GapModuleTransposition.Proofs
