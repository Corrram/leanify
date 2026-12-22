import GapChosenAdjoints.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapChosenAdjoints.Proofs
open GapChosenAdjoints Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i f g A h e
  change A.1 = g at h
  subst f g
  exact ⟨_,_,_,_,rfl,rfl,⟨A.2.adj⟩⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i f g A h e
  change A.1 = f at h
  subst f g
  exact ⟨_,_,_,_,rfl,rfl,⟨A.2.adj⟩⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i A f g h
  rcases h with ⟨rfl,rfl⟩
  exact ⟨_,_,_,_,rfl,rfl,⟨A.2.2.adj⟩⟩⟩

end GapChosenAdjoints.Proofs
