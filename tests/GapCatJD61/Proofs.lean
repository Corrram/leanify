import GapCatJD61.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD61.Proofs
open GapCatJD61 Leanify.Types CategoryTheory

section
variable {C : Type} [Leanify.Types.SmallCategory C]
unseal JFSetCatOf in
theorem submono (A : JDSubfunctorOf C) : Mono (JDSubfunctorInclOf A) := (inferInstance : Mono A.2.ι)
variable {F G : UFunctorOf C JFSetCatOf}
theorem rangeEpi {F G : C ⥤ Type} (α : F ⟶ G) : Epi (Subfunctor.toRange α) := inferInstance
theorem subepi0 {F G : C ⥤ Type} (α : F ⟶ G) (h : Epi α) : IsIso (Subfunctor.range α).ι := by
  have : Epi (Subfunctor.toRange α ≫ (Subfunctor.range α).ι) := by rw [Subfunctor.toRange_ι]; exact h
  have := epi_of_epi (Subfunctor.toRange α) (Subfunctor.range α).ι
  exact isIso_of_mono_of_epi _
theorem subepic0 {F G : C ⥤ Type} (α : F ⟶ G) (h : IsIso (Subfunctor.range α).ι) : Epi α := by
  rw [← Subfunctor.toRange_ι α]
  exact epi_comp _ _
theorem subfactor0 {F G : C ⥤ Type} (α : F ⟶ G) (h : Mono α) : Nonempty (F ≅ (Subfunctor.range α).toFunctor) := by
  have : Mono (Subfunctor.toRange α ≫ (Subfunctor.range α).ι) := by rw [Subfunctor.toRange_ι]; exact h
  have := mono_of_mono (Subfunctor.toRange α) (Subfunctor.range α).ι
  have := isIso_of_mono_of_epi (Subfunctor.toRange α)
  exact ⟨asIso (Subfunctor.toRange α)⟩
unseal JFSetCatOf in
theorem subepi (α : F ⟶ G) (h : Epi α) : IsIso (JDSubfunctorInclOf (JDSubfunctorRangeOf α)) := subepi0 (F := JDSetFun F) (G := JDSetFun G) α h
unseal JFSetCatOf in
theorem subepic (α : F ⟶ G) (h : IsIso (JDSubfunctorInclOf (JDSubfunctorRangeOf α))) : Epi α := subepic0 (F := JDSetFun F) (G := JDSetFun G) α h
unseal JFSetCatOf in
theorem subfactor (α : F ⟶ G) (h : Mono α) : Nonempty (F ≅ JDSubfunctorFunOf (JDSubfunctorRangeOf α)) := subfactor0 (F := JDSetFun F) (G := JDSetFun G) α h
end
/- submono -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ F A _
  exact submono A⟩
/- subepi -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ F G α A _ h hh
  subst h
  exact subepi α hh⟩
/- subepic -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ F G α A _ h hh
  subst h
  exact subepic α hh⟩
/- subfactor -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ F G α A H _ h hH hh
  subst h hH
  exact subfactor α hh⟩

end GapCatJD61.Proofs
