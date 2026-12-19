import GapIndexedWords.Article

namespace GapIndexedWords.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X ⟨n, w⟩
  exact congrArg (Sigma.mk n) (List.Vector.ofFn_get w)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X w
  exact List.Vector.reverse_get_zero⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X ⟨n, w⟩
  exact congrArg (Sigma.mk n) (List.Vector.cons_head_tail w)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X x
  rfl⟩

end GapIndexedWords.Proofs
