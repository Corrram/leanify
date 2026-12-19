import GapQuotientDescent.Article

namespace GapQuotientDescent.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ A _ x
  let _ := x.1.property
  exact congrArg (Sigma.mk x.1) ((MonoidHom.domRestrictHomKerEquiv A x.1.val).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ A _ x
  let _ := x.1.property
  exact congrArg (Sigma.mk x.1) ((MonoidHom.domRestrictHomKerEquiv A x.1.val).apply_symm_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ A _ x h
  let _ := x.1.property
  exact (congrArg (MonoidHom.domRestrictHomKerEquiv A x.1.val) h).trans (map_one _)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ A _ x
  let _ := x.1.property
  exact congrArg (Sigma.mk x.1) ((AddMonoidHom.domRestrictHomKerEquiv A x.1.val).symm_apply_apply x.2)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro G _ A _ x
  let _ := x.1.property
  exact congrArg (Sigma.mk x.1) ((AddMonoidHom.domRestrictHomKerEquiv A x.1.val).apply_symm_apply x.2)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro G _ A _ x h
  let _ := x.1.property
  exact (congrArg (AddMonoidHom.domRestrictHomKerEquiv A x.1.val) h).trans (map_zero _)⟩

end GapQuotientDescent.Proofs
