import JoinCategories.Article

/-! # Proofs of the claims of `article.tex`

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace JoinCategories.Proofs
open JoinCategories Leanify.Types CategoryTheory

/- twice -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _
  exact ⟨Functor.FullyFaithful.ofFullyFaithful (Idempotents.toKaroubi C)⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _
  exact (inferInstance : (Idempotents.toKaroubi (Idempotents.Karoubi C)).IsEquivalence)⟩

/- join -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ D _
  exact ⟨Functor.FullyFaithful.ofFullyFaithful (Join.inclLeft C D)⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ D _
  exact ⟨Functor.FullyFaithful.ofFullyFaithful (Join.inclRight C D)⟩⟩

/- both -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ D _
  exact (inferInstance : (Idempotents.toKaroubi (Join C D)).Faithful)⟩

/- ends -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ D _ F h
  have : F.IsEquivalence := h
  exact (inferInstance : F.Faithful)⟩

end JoinCategories.Proofs
