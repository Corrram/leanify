import GapBicategoryExtensions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBicategoryExtensions.Proofs
open GapBicategoryExtensions Leanify.Types CategoryTheory

theorem uniqueLeftExtension {B : Type} [Leanify.Types.SmallBicategory B] {f g : JFBKCellOf B}
    {E K : JFBKLeftExtensionOf B}
    (he : JFBKLeftExtensionForOf g E ∧ JFBKLeftExtensionRelativeOf f E)
    (hk : JFBKLeftExtensionForOf g K ∧ JFBKLeftExtensionRelativeOf f K)
    (h : JFBKLeftExtensionKanOf E ∧ JFBKLeftExtensionKanOf K) :
    JFBKCellIsoOf (JFBKLeftExtensionCellOf K) (JFBKLeftExtensionCellOf E) := by
  obtain ⟨a,b,c,p,q,E⟩ := E
  obtain ⟨x,y,z,u,v,K⟩ := K
  have hp := he.2.trans hk.2.symm
  have hq := he.1.trans hk.1.symm
  change (⟨a,b,p⟩ : JFBKCellOf B) = ⟨x,y,u⟩ at hp
  change (⟨a,c,q⟩ : JFBKCellOf B) = ⟨x,z,v⟩ at hq
  cases hp
  cases hq
  have i : E ≅ K := Limits.IsInitial.uniqueUpToIso h.1.some h.2.some
  exact ⟨_,_,_,_,rfl,rfl,⟨(StructuredArrow.proj _ _).mapIso i⟩⟩

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro B _ f g E he K hk u v hu hv h
  subst u v
  exact uniqueLeftExtension he hk h⟩

theorem absoluteLeftExtension {B : Type} [Leanify.Types.SmallBicategory B]
    {E : JFBKLeftExtensionOf B} (h : JFBKLeftExtensionAbsoluteOf E) : JFBKLeftExtensionKanOf E :=
  ⟨Bicategory.LeftExtension.IsAbsKan.isKan h.some⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h
  exact absoluteLeftExtension h⟩

theorem uniqueRightExtension {B : Type} [Leanify.Types.SmallBicategory B] {f g : JFBKCellOf B}
    {E K : JFBKRightExtensionOf B}
    (he : JFBKRightExtensionForOf g E ∧ JFBKRightExtensionRelativeOf f E)
    (hk : JFBKRightExtensionForOf g K ∧ JFBKRightExtensionRelativeOf f K)
    (h : JFBKRightExtensionKanOf E ∧ JFBKRightExtensionKanOf K) :
    JFBKCellIsoOf (JFBKRightExtensionCellOf K) (JFBKRightExtensionCellOf E) := by
  obtain ⟨a,b,c,p,q,E⟩ := E
  obtain ⟨x,y,z,u,v,K⟩ := K
  have hp := he.2.trans hk.2.symm
  have hq := he.1.trans hk.1.symm
  change (⟨a,b,p⟩ : JFBKCellOf B) = ⟨x,y,u⟩ at hp
  change (⟨a,c,q⟩ : JFBKCellOf B) = ⟨x,z,v⟩ at hq
  cases hp
  cases hq
  have i : E ≅ K := Limits.IsTerminal.uniqueUpToIso h.1.some h.2.some
  exact ⟨_,_,_,_,rfl,rfl,⟨(CostructuredArrow.proj _ _).mapIso i⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro B _ f g E he K hk u v hu hv h
  subst u v
  exact uniqueRightExtension he hk h⟩

end GapBicategoryExtensions.Proofs
