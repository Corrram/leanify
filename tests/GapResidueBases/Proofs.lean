import GapResidueBases.Article

namespace GapResidueBases.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ Q
  exact congrArg (Sigma.mk Q.val) (AdjoinRoot.isAdjoinRoot_root_eq_root Q.val).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ Q i
  exact (AdjoinRoot.powerBasis' Q.property).basis_eq_pow i⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ Q ⟨q,x⟩ h p rfl
  change q = Q at h
  subst Q
  exact congrArg (Sigma.mk q) (AdjoinRoot.mk_leftInverse q.property x)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ Q
  exact congrArg (Sigma.mk Q.val) (AdjoinRoot.isAdjoinRoot_root_eq_root Q.val).symm⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ Q i
  exact (AdjoinRoot.powerBasis Q.property).basis_eq_pow i⟩

end GapResidueBases.Proofs
