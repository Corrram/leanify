import GapCatJD47.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD47.Proofs
open GapCatJD47 Leanify.Types CategoryTheory


theorem iso_of_eq {C : Type*} [Category* C] {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W} (h : (⟨X, ⟨Y, f⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨Z, ⟨W, g⟩⟩) (hg : IsIso g) : IsIso f := by
  cases h
  exact hg

section
open Limits
variable {K A B T : Type} [Leanify.Types.SmallCategory K] [Leanify.Types.SmallCategory A] [Leanify.Types.SmallCategory B] [Leanify.Types.SmallCategory T] {F : A ⥤ T} {G : B ⥤ T} {P : K ⥤ A} {Q : K ⥤ B}
  {β : P ⋙ F ≅ Q ⋙ G}
theorem cp_surj (h : (JDToCatPull F G P Q β).IsEquivalence) [G.EssSurj] : P.EssSurj where
  mem_essImage a := by
    obtain ⟨X, ⟨e⟩⟩ := h.essSurj.mem_essImage (⟨a, G.objPreimage (F.obj a), (G.objObjPreimageIso (F.obj a)).symm⟩ : CategoricalPullback F G)
    exact ⟨X, ⟨(CategoricalPullback.π₁ F G).mapIso e⟩⟩
theorem cp_faithful (h : (JDToCatPull F G P Q β).IsEquivalence) [G.Faithful] : P.Faithful where
  map_injective {X Y f g} e := by
    apply h.faithful.map_injective
    apply CategoricalPullback.hom_ext
    · exact e
    · apply G.map_injective
      have hf := β.hom.naturality f
      have hg := β.hom.naturality g
      have : β.hom.app X ≫ G.map (Q.map f) = β.hom.app X ≫ G.map (Q.map g) := by
        rw [show β.hom.app X ≫ G.map (Q.map f) = F.map (P.map f) ≫ β.hom.app Y from hf.symm, show β.hom.app X ≫ G.map (Q.map g) = F.map (P.map g) ≫ β.hom.app Y from hg.symm, e]
      have e' : β.inv.app X ≫ β.hom.app X = 𝟙 _ := β.inv_hom_id_app X
      have := congrArg (fun k => β.inv.app X ≫ k) this
      have q : G.map (Q.map f) = G.map (Q.map g) := by simpa only [← Category.assoc, e', Category.id_comp] using this
      exact q
theorem cp_full (h : (JDToCatPull F G P Q β).IsEquivalence) [G.Full] : P.Full where
  map_surjective {X Y} u := by
    let v : Q.obj X ⟶ Q.obj Y := G.preimage (β.inv.app X ≫ F.map u ≫ β.hom.app Y)
    let w : (JDToCatPull F G P Q β).obj X ⟶ (JDToCatPull F G P Q β).obj Y := ⟨u, v, by
      have e : β.hom.app X ≫ β.inv.app X = 𝟙 _ := β.hom_inv_id_app X
      change F.map u ≫ β.hom.app Y = β.hom.app X ≫ G.map v
      simp only [v, Functor.map_preimage]
      rw [← Category.assoc, e, Category.id_comp]⟩
    obtain ⟨f, hf⟩ := h.full.map_surjective w
    exact ⟨f, congrArg CategoricalPullback.Hom.fst hf⟩
end
/- catpullsurj -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro K _ A _ B _ T _ F G P Q U V α hU hV ⟨β, hα, h⟩ hG
  exact cp_surj h⟩
/- catpullfaithful -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro K _ A _ B _ T _ F G P Q U V α hU hV ⟨β, hα, h⟩ hG
  exact cp_faithful h⟩
/- catpullfull -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro K _ A _ B _ T _ F G P Q U V α hU hV ⟨β, hα, h⟩ hG
  exact cp_full h⟩
/- catpullequiv -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro K _ A _ B _ T _ F G P Q U V α hU hV ⟨β, hα, h⟩ hG
  have := hG.essSurj
  have := hG.full
  have := hG.faithful
  exact { faithful := cp_faithful h, full := cp_full h, essSurj := cp_surj h }⟩
/- catpulliso -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro K _ A _ B _ T _ F G P Q U V α hU hV ⟨β, hα, h⟩
  exact iso_of_eq hα (inferInstanceAs (IsIso β.hom))⟩

end GapCatJD47.Proofs
