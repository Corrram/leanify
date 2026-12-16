import GapCatJD31.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD31.Proofs
open GapCatJD31 Leanify.Types CategoryTheory

theorem in_surj {G E C : Type} [Group G] [Leanify.Types.SmallCategory C] [TypeFamilyOf C E] [VDFunctorFamilyOf C E] (F : C ⥤ FintypeCat.{0})
    (i : F ⋙ FintypeCat.incl ≅ VDFun C E) (x : E) : ∃ y : F.obj (fibreIndexOf (ι := C) x), VDIn (E := E) _ (i.hom.app _ y) = x := by
  obtain ⟨y, hy⟩ : ∃ y, i.hom.app (fibreIndexOf (ι := C) x) y = (famEquivOf C E x).2 := by
    refine ⟨i.inv.app _ (famEquivOf C E x).2, ?_⟩
    have q := congrArg (fun t => t (famEquivOf C E x).2) (i.inv_hom_id_app (fibreIndexOf (ι := C) x))
    exact q
  exact ⟨y, (congrArg (VDIn (E := E) _) hy).trans (VDIn_self x)⟩
/- natone -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ E _ _ _ G _ a x _ ⟨F, m, i, h, _⟩
  obtain ⟨y, hy⟩ := in_surj (G := G) F i x
  rw [← hy, h, one_smul]⟩
/- natmul -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ E _ _ _ G _ a x _ g h ⟨F, m, i, k, _⟩
  obtain ⟨y, hy⟩ := in_surj (G := G) F i x
  rw [← hy, k, k, k, mul_smul]⟩
/- natfibre -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ E _ _ _ G _ a x X g ⟨⟨F, m, i, k, _⟩, _, hx⟩
  obtain ⟨y, hy⟩ := in_surj (G := G) F i x
  refine ⟨trivial, ?_⟩
  rw [← hy, k]
  exact (VDIn_index _ _).trans hx⟩

end GapCatJD31.Proofs
