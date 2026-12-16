import CommaCategories.Article

/-! # Proofs of the claims of `article.tex`

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace CommaCategories.Proofs
open CommaCategories Leanify.Types CategoryTheory

/- join -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ D _
  exact ⟨Functor.FullyFaithful.ofFullyFaithful (Join.inclLeft C D)⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ D _
  exact ⟨Functor.FullyFaithful.ofFullyFaithful (Join.inclRight C D)⟩⟩

/- arrows -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ D _ F X
  exact ⟨(inferInstance : (StructuredArrow.proj X F).Faithful), (inferInstance : (StructuredArrow.proj X F).ReflectsIsomorphisms)⟩⟩

/- coarrows -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ D _ F X
  exact ⟨(inferInstance : (CostructuredArrow.proj F X).Faithful), (inferInstance : (CostructuredArrow.proj F X).ReflectsIsomorphisms)⟩⟩

/- final -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ D _ F X h
  exact h.out X⟩

/- comma -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ D _ F G X Y f P _
  infer_instance⟩

/- objects -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ D _ F G X Y h
  exact congrArg _ h⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro C _ D _ F G X Y h
  exact congrArg _ h⟩

/- limits -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro C _ _ D _ _ F G _
  exact ⟨fun J _ _ => inferInstance⟩⟩

/- twice -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro C _
  exact ⟨Functor.FullyFaithful.ofFullyFaithful (Idempotents.toKaroubi C)⟩⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro C _
  exact (inferInstance : (Idempotents.toKaroubi (Idempotents.Karoubi C)).IsEquivalence)⟩

end CommaCategories.Proofs
