import GapCatJD41.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD41.Proofs
open GapCatJD41 Leanify.Types CategoryTheory


section
variable {K A B T : Type} [Leanify.Types.SmallCategory K] [Leanify.Types.SmallCategory A] [Leanify.Types.SmallCategory B] [Leanify.Types.SmallCategory T] {F : A ⥤ T} {G : B ⥤ T} {P : K ⥤ A} {Q : K ⥤ B}
  {β : P ⋙ F ⟶ Q ⋙ G}
theorem comma_obj (h : (JDToComma F G P Q β).IsIso) (a : A) (b : B) (f : F.obj a ⟶ G.obj b) : ∃ X, P.obj X = a ∧ Q.obj X = b := by
  obtain ⟨X, hX⟩ := h.bijective_obj.2 (⟨a, b, f⟩ : Comma F G)
  exact ⟨X, congrArg Comma.left hX, congrArg Comma.right hX⟩
theorem comma_surj (h : (JDToComma F G P Q β).IsIso) [G.EssSurj] : P.EssSurj where
  mem_essImage a := by
    obtain ⟨X, hX, _⟩ := comma_obj h a (G.objPreimage (F.obj a)) (G.objObjPreimageIso (F.obj a)).inv
    exact ⟨X, ⟨eqToIso hX⟩⟩
theorem comma_surjr (h : (JDToComma F G P Q β).IsIso) [F.EssSurj] : Q.EssSurj where
  mem_essImage b := by
    obtain ⟨X, _, hX⟩ := comma_obj h (F.objPreimage (G.obj b)) b (F.objObjPreimageIso (G.obj b)).hom
    exact ⟨X, ⟨eqToIso hX⟩⟩
theorem comma_ext (h : (JDToComma F G P Q β).IsIso) {X Y : K} {g k : X ⟶ Y} (h₁ : P.map g = P.map k) (h₂ : Q.map g = Q.map k) : g = k :=
  h.faithful.map_injective (Comma.hom_ext _ _ h₁ h₂)
theorem comma_iso (h : (JDToComma F G P Q β).IsIso) {X Y : K} (g : X ⟶ Y) (h₁ : IsIso (P.map g)) (h₂ : IsIso (Q.map g)) : IsIso g := by
  have := h.full
  have := h.faithful
  let i : P.obj X ≅ P.obj Y := asIso (P.map g)
  let j : Q.obj X ≅ Q.obj Y := asIso (Q.map g)
  have e : (JDToComma F G P Q β).map g = (Comma.isoMk (X := (JDToComma F G P Q β).obj X) (Y := (JDToComma F G P Q β).obj Y) i j
      ((JDToComma F G P Q β).map g).w).hom := Comma.hom_ext _ _ rfl rfl
  have : IsIso ((JDToComma F G P Q β).map g) := by rw [e]; infer_instance
  exact isIso_of_reflects_iso g (JDToComma F G P Q β)
end
/- commasurj -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro K _ A _ B _ T _ F G P Q U V α hU hV ⟨β, _, h⟩ hG
  exact comma_surj h⟩
/- commasurjr -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro K _ A _ B _ T _ F G P Q U V α hU hV ⟨β, _, h⟩ hF
  exact comma_surjr h⟩
/- commaobj -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro K _ A _ B _ T _ F G P Q U V α X Y Z W f hU hV ⟨β, _, h⟩ ⟨hZ, hW⟩
  subst hZ hW
  exact comma_obj h X Y f⟩
/- commaeq -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro K _ A _ B _ T _ F G P Q U V α X Y g k hU hV ⟨β, _, h⟩ ⟨h₁, h₂⟩
  exact comma_ext h h₁ h₂⟩
/- commaiso -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro K _ A _ B _ T _ F G P Q U V α X Y g k hU hV ⟨β, _, h⟩ ⟨h₁, h₂⟩
  exact comma_iso h g h₁ h₂⟩

end GapCatJD41.Proofs
