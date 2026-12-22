import GapGraphPathImages.Article

namespace GapGraphPathImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, G, u, v, p⟩
  exact congrArg (fun q => (⟨V, G, u, v, q⟩ : SimplePathEntry)) (Subtype.ext (SimpleGraph.Walk.reverse_reverse p.val))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, G, W, H, e, u, v, p⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, G, u⟩
  exact Nat.cast_zero⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, G, u, v, ⟨h⟩⟩
  exact Nat.cast_one⟩

end GapGraphPathImages.Proofs
