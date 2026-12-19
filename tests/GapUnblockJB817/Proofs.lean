import GapUnblockJB817.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB817.Proofs
open GapUnblockJB817 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.h
  exact z.μ.toFiniteSpanningSetsIn.disjointed.spanning⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.h
  exact (z.μ.toFiniteSpanningSetsIn.prod (MeasureTheory.Measure.FiniteSpanningSetsIn.ofLE z.hν z.μ.toFiniteSpanningSetsIn)).spanning⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  let _ := z.h
  exact (MeasureTheory.Measure.FiniteSpanningSetsIn.pi (μ := fun _ : Fin z.n => z.μ) (C := fun _ => {K | IsCompact K}) (fun _ => z.μ.finiteSpanningSetsInCompact)).spanning⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  exact (MeasureTheory.Measure.finiteSpanningSetsIn_volumeIoiPow_range_Iio z.n).finite _⟩

end GapUnblockJB817.Proofs
