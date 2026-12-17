import ModuleAdjectives.Article

/-! # Proofs of the claims of `article.tex`

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace ModuleAdjectives.Proofs
open ModuleAdjectives Leanify.Types

/- noetherian -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ M _ _ _ h
  have := h
  exact (isNoetherian_of_isNoetherianRing_of_finite R M)⟩

/- presented -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ M _ _ _; infer_instance⟩

/- finiteset -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ M _ _ h
  have := h
  infer_instance⟩

/- algebra -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ A _ _ h
  have := h
  infer_instance⟩

/- free -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ _ A _ _ h
  have := h
  infer_instance⟩

end ModuleAdjectives.Proofs
