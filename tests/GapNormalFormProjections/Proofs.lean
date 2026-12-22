import GapNormalFormProjections.Article

namespace GapNormalFormProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro G _ D ⟨d,u⟩ hu ⟨e,v⟩ hv h k
  change d = D at hu
  change e = D at hv
  subst d e
  change u.head = v.head at h
  change u.toList = v.toList at k
  apply congrArg (Sigma.mk D)
  cases u
  cases v
  simp_all⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ D T _
  exact (T.2.compl 1).nonempty_right⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ D T _
  exact (T.2.compl (-1)).nonempty_right⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro G _ D ⟨d,u⟩ hu ⟨e,v⟩ hv h k
  change d = D at hu
  change e = D at hv
  subst d e
  let _ := D.groups
  change u.head = v.head at h
  change (⟨D,u.toWord⟩ : AmalgamLetterWord G) = ⟨D,v.toWord⟩ at k
  have hw : u.toWord = v.toWord := eq_of_heq (Sigma.mk.inj k).2
  exact congrArg (Sigma.mk D) (Monoid.PushoutI.NormalWord.ext h (congrArg Monoid.CoprodI.Word.toList hw))⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro G _ D
  let _ := D.groups
  exact D.transversals.one_mem⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro N _ G _ x
  exact congrArg SemidirectProduct.left (inv_inv x.2)⟩

end GapNormalFormProjections.Proofs
