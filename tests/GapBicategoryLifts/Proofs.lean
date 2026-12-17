import GapBicategoryLifts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBicategoryLifts.Proofs
open GapBicategoryLifts Leanify.Types CategoryTheory

theorem uniqueLeftLift {B : Type} [Leanify.Types.SmallBicategory B] {f g : JFBKCellOf B}
    {E K : JFBKLeftLiftOf B}
    (he : JFBKLeftLiftForOf g E ∧ JFBKLeftLiftRelativeOf f E)
    (hk : JFBKLeftLiftForOf g K ∧ JFBKLeftLiftRelativeOf f K)
    (h : JFBKLeftLiftKanOf E ∧ JFBKLeftLiftKanOf K) :
    JFBKCellIsoOf (JFBKLeftLiftCellOf K) (JFBKLeftLiftCellOf E) := by
  obtain ⟨a,b,c,p,q,E⟩ := E
  obtain ⟨x,y,z,u,v,K⟩ := K
  have hp := he.2.trans hk.2.symm
  have hq := he.1.trans hk.1.symm
  change (⟨b,a,p⟩ : JFBKCellOf B) = ⟨y,x,u⟩ at hp
  change (⟨c,a,q⟩ : JFBKCellOf B) = ⟨z,x,v⟩ at hq
  cases hp
  cases hq
  have i : E ≅ K := Limits.IsInitial.uniqueUpToIso h.1.some h.2.some
  exact ⟨_,_,_,_,rfl,rfl,⟨(StructuredArrow.proj _ _).mapIso i⟩⟩

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro B _ f g E he K hk u v hu hv h
  subst u v
  exact uniqueLeftLift he hk h⟩

theorem absoluteLeftLift {B : Type} [Leanify.Types.SmallBicategory B]
    {E : JFBKLeftLiftOf B} (h : JFBKLeftLiftAbsoluteOf E) : JFBKLeftLiftKanOf E :=
  ⟨Bicategory.LeftLift.IsAbsKan.isKan h.some⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h
  exact absoluteLeftLift h⟩

theorem uniqueRightLift {B : Type} [Leanify.Types.SmallBicategory B] {f g : JFBKCellOf B}
    {E K : JFBKRightLiftOf B}
    (he : JFBKRightLiftForOf g E ∧ JFBKRightLiftRelativeOf f E)
    (hk : JFBKRightLiftForOf g K ∧ JFBKRightLiftRelativeOf f K)
    (h : JFBKRightLiftKanOf E ∧ JFBKRightLiftKanOf K) :
    JFBKCellIsoOf (JFBKRightLiftCellOf K) (JFBKRightLiftCellOf E) := by
  obtain ⟨a,b,c,p,q,E⟩ := E
  obtain ⟨x,y,z,u,v,K⟩ := K
  have hp := he.2.trans hk.2.symm
  have hq := he.1.trans hk.1.symm
  change (⟨b,a,p⟩ : JFBKCellOf B) = ⟨y,x,u⟩ at hp
  change (⟨c,a,q⟩ : JFBKCellOf B) = ⟨z,x,v⟩ at hq
  cases hp
  cases hq
  have i : E ≅ K := Limits.IsTerminal.uniqueUpToIso h.1.some h.2.some
  exact ⟨_,_,_,_,rfl,rfl,⟨(CostructuredArrow.proj _ _).mapIso i⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro B _ f g E he K hk u v hu hv h
  subst u v
  exact uniqueRightLift he hk h⟩

theorem absoluteRightLift {B : Type} [Leanify.Types.SmallBicategory B]
    {E : JFBKRightLiftOf B} (h : JFBKRightLiftAbsoluteOf E) : JFBKRightLiftKanOf E :=
  ⟨Bicategory.RightLift.IsAbsKan.isKan h.some⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rename_i h
  exact absoluteRightLift h⟩

end GapBicategoryLifts.Proofs
