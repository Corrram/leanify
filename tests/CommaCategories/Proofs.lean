import CommaCategories.Article

/-! # Proofs of the claims of `article.tex`

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace CommaCategories.Proofs
open CommaCategories Leanify.Types CategoryTheory

/- arrows -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ D _ F X
  exact ⟨(inferInstance : (StructuredArrow.proj X F).Faithful), (inferInstance : (StructuredArrow.proj X F).ReflectsIsomorphisms)⟩⟩

/- coarrows -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ D _ F X
  exact ⟨(inferInstance : (CostructuredArrow.proj F X).Faithful), (inferInstance : (CostructuredArrow.proj F X).ReflectsIsomorphisms)⟩⟩

/- final -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ D _ F X h
  exact h.out X⟩

/- comma -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ D _ F G X Y f P _
  infer_instance⟩

/- objects -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ D _ F G X Y h
  exact congrArg _ h⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ D _ F G X Y h
  exact congrArg _ h⟩

/- limits -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ _ D _ _ F G _
  exact ⟨fun J _ _ => inferInstance⟩⟩

end CommaCategories.Proofs
