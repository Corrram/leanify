import ConcreteCategories.Article

/-! # Proofs of the claims of `article.tex`

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace ConcreteCategories.Proofs
open ConcreteCategories Leanify.Types CategoryTheory

/- presheaf -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ F ⟨_, _⟩
  infer_instance⟩

/- composite -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G C _ F ⟨_, _⟩
  exact (inferInstance : (F ⋙ G).Faithful)⟩

/- values -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro F X Y f _
  infer_instance⟩

/- components -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ X F G a _
  infer_instance⟩

end ConcreteCategories.Proofs
