import GapSkyscraperSectionMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSkyscraperSectionMaps.Proofs
open GapSkyscraperSectionMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S h
  let _ := S.prod
  change S.u = 𝟙 S.M at h
  rw [h]
  exact congrArg (fun f : S.P.skyscraperPresheaf S.M ⟶ S.P.skyscraperPresheaf S.M => f.app (Opposite.op S.X)) ((S.P.skyscraperPresheafFunctor (A := C)).map_id S.M)⟩

end GapSkyscraperSectionMaps.Proofs
