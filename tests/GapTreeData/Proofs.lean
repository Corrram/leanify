import GapTreeData.Article

namespace GapTreeData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro _ p ⟨q, t⟩ _ rfl
  exact congrArg (Sigma.mk q) (PFunctor.W.mk_dest t)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro _ p ⟨q, t⟩ _ rfl
  exact congrArg (Sigma.mk q) (PFunctor.M.mk_dest t)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X _ S _ rfl
  rfl⟩

end GapTreeData.Proofs
