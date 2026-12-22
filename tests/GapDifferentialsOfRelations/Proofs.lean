import GapDifferentialsOfRelations.Article

namespace GapDifferentialsOfRelations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ P x _
  let _ := x.1.2.1.property
  simp only [Algebra.PreSubmersivePresentation.differential, Module.Basis.constr_basis]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ P a
  exact P.2.2.quotientEquiv.apply_symm_apply a⟩

end GapDifferentialsOfRelations.Proofs
