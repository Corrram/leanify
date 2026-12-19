import GapCyclotomicEmbeddings.Article

namespace GapCyclotomicEmbeddings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n, ⟨z⟩, K, L, k, l, a, ⟨e⟩, ⟨h⟩, u, hu⟩
  exact congrArg (fun y => (⟨L, y⟩ : CyclotomicRootValue)) (IsCyclotomicExtension.fromZetaAut_spec hu h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n, ⟨z⟩, K, L, k, l, a, ⟨e⟩, ⟨h⟩, u, hu⟩
  exact congrArg (fun y => (⟨L, y⟩ : CyclotomicRootValue)) (hu.embeddingsEquivPrimitiveRoots_apply_coe L h (AlgHom.id K L))⟩

end GapCyclotomicEmbeddings.Proofs
