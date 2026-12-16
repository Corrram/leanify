import NamedCategories.Article

/-! # Proofs of the claims of `article.tex`

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace NamedCategories.Proofs
open NamedCategories Leanify.Types CategoryTheory

/- adjoint -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ F G ⟨h⟩
  exact h.leftAdjoint_preservesColimits⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ F G ⟨h⟩
  exact h.rightAdjoint_preservesLimits⟩

/- complete -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; exact RDCompHausComplete.out⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; exact RDTopCocomplete.out⟩

/- forgetful -/
unseal JFSetCatOf in
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; exact (inferInstance : (forget GrpCat.{0}).Faithful)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩⟩

/- modules -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ F _
  infer_instance⟩

end NamedCategories.Proofs
