import GapMonoidalComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMonoidalComponents.Proofs
open GapMonoidalComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c m D d t F A _
  exact fun X Y => (A.2.μIso X Y).isIso_hom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c m D d t F A _
  exact A.2.εIso.isIso_hom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c m D d t F G A _
  exact A.2.2.isMonoidal⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c m D d t F G A _
  exact fun {_ _} f => A.2.2.natTrans.naturality f⟩

end GapMonoidalComponents.Proofs
