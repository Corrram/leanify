import ObjectPhrases.Article

/-! # Proofs of the claims of `article.tex`

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace ObjectPhrases.Proofs
open ObjectPhrases Leanify.Types CategoryTheory

/- bound -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ X Y f h
  have := h
  infer_instance⟩

/- signature -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ X f h
  have := h
  infer_instance⟩

/- built -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros
  infer_instance⟩

/- named -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X Y f h
  have := h
  infer_instance⟩

end ObjectPhrases.Proofs
