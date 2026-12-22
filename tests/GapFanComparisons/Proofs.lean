import GapFanComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFanComparisons.Proofs
open GapFanComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A h
  obtain ⟨l⟩ := h
  exact ⟨l.isWeakLimit⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A h
  obtain ⟨l⟩ := h
  exact fun T => ⟨l.desc T,l.fac T⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c A h
  obtain ⟨l⟩ := h
  exact ⟨l.isWeakLimit⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c A h
  obtain ⟨l⟩ := h
  exact fun T => ⟨l.desc T,l.fac T⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C hC A
  exact A.2.2.2.2.2.condition⟩

end GapFanComparisons.Proofs
