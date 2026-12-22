import GapUnaryTreeData.Article

namespace GapUnaryTreeData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro t u x y rfl ⟨rfl,rfl⟩
  exact Nat.cast_succ (WType.toNat t)⟩

end GapUnaryTreeData.Proofs
