import GapCatJD58.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD58.Proofs
open GapCatJD58 Leanify.Types CategoryTheory

/- monothin -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ X P Q g h
  exact Subsingleton.elim _ _⟩
/- monoarrow -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ X P Q g h
  exact P.property⟩
/- monomk -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ X Y f _
  exact ⟨MonoOver.mk f, rfl, rfl⟩⟩

end GapCatJD58.Proofs
