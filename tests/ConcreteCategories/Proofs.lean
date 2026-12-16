import ConcreteCategories.Article

/-! # Proofs of the claims of `article.tex`

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace ConcreteCategories.Proofs
open ConcreteCategories Leanify.Types CategoryTheory

/- presheaf -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ F ⟨_, _⟩
  infer_instance⟩

/- modules -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ F _
  infer_instance⟩

/- conservative -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ F ⟨_, _⟩
  infer_instance⟩

/- composite -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ F G ⟨_, _⟩
  exact (inferInstance : (F ⋙ G).Faithful)⟩

/- adjoint -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ F G ⟨h⟩
  exact h.leftAdjoint_preservesColimits⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ F G ⟨h⟩
  exact h.rightAdjoint_preservesLimits⟩

/- values -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro F X Y f _
  infer_instance⟩

/- components -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro C _ X F G a _
  infer_instance⟩

/- forgetful -/
unseal JFSetCatOf in
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; exact (inferInstance : (forget GrpCat.{0}).Faithful)⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; infer_instance⟩

/- complete -/
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; exact RDCompHausComplete.out⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; exact RDTopCocomplete.out⟩

end ConcreteCategories.Proofs
