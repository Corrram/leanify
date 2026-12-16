import GapCatJD24.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD24.Proofs
open GapCatJD24 Leanify.Types CategoryTheory

/- trivcommmon -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ _
  exact ⟨Limits.IsInitial.ofUnique (CommMon.trivial C)⟩⟩
/- trivbimon -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ _
  exact ⟨Limits.IsInitial.ofUniqueHom (X := Bimon.trivial C) (fun Y => Bimon.trivialTo Y) (fun Y m => Comon.Hom.ext (Subsingleton.elim (α := (Mon.trivial C ⟶ Y.X)) _ _))⟩⟩
/- trivbimonterm -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ _
  exact ⟨(Limits.IsTerminal.ofUnique (Comon.trivial (Mon C)) : Limits.IsTerminal (C := Comon (Mon C)) _)⟩⟩
/- trivcomonterm -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _
  exact ⟨Limits.IsTerminal.ofUnique (Comon.trivial C)⟩⟩

end GapCatJD24.Proofs
