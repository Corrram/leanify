import GapHomologicalSquares.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHomologicalSquares.Proofs
open GapHomologicalSquares Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  rcases A with ⟨X,n,Z,⟨a,b⟩⟩
  rintro ⟨c,d⟩ h k
  change c = a at h
  have t : d = b := funext k
  subst c d
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h A
  let _ := A.2.down.1
  exact (A.1.isPullbackEquivIsLimitKernelFork A.2.down.2).lift_self⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC h A
  let _ := A.2.down.1
  exact (A.1.isPushoutEquivIsColimitCokernelCofork A.2.down.2).desc_self⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro A B h e x
  exact e.symm_apply_apply x⟩

end GapHomologicalSquares.Proofs
