import GapLocalConstantPullbacks.Article

namespace GapLocalConstantPullbacks.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨Y,S,T,f,g,a⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨Y,S,T,g⟩
  exact (CompHausLike.LocallyConstant.counitApp Y.obj).naturality g.op⟩

end GapLocalConstantPullbacks.Proofs
