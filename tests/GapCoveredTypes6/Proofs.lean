import GapCoveredTypes6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoveredTypes6.Proofs
open GapCoveredTypes6 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ a b; exact Set.finite_Ico a b⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ a b; exact Set.finite_Ioc a b⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ _ a b; exact Set.finite_Ioo a b⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ _ b; exact Set.finite_Iic b⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ _ b; exact Set.finite_Iio b⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ _ a; exact Set.finite_Ici a⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ _ a; exact Set.finite_Ioi a⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rfl⟩

end GapCoveredTypes6.Proofs
