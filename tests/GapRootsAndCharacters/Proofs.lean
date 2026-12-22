import GapRootsAndCharacters.Article

namespace GapRootsAndCharacters.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, n, f, x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G, H, g, ⟨h⟩, f⟩
  exact (IsCyclic.monoidHomMulEquivRootsOfUnityOfGenerator h H).symm_apply_apply f⟩

end GapRootsAndCharacters.Proofs
