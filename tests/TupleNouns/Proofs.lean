import TupleNouns.Article
import Mathlib.Tactic.Linarith

/-! # Proofs of the claims of `article.tex`

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace TupleNouns.Proofs
open TupleNouns Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, fun _ _ _ _ hS => hS.comp hS⟩
theorem proof1 : obligation1 := ⟨True.intro, fun _ _ _ _ hT => hT.comp hT⟩
theorem proof2 : obligation2 := ⟨True.intro, fun _ _ _ S _ y => dist_self (S y)⟩
theorem proof3 : obligation3 := ⟨True.intro, fun _ _ z => dist_self z⟩
theorem proof4 : obligation4 := ⟨True.intro, fun _ _ _ _ _ _ _ hψ _ => hψ.comp hψ⟩
theorem proof5 : obligation5 := ⟨True.intro, fun _ _ _ _ _ _ _ _ h => mul_inv_cancel h⟩
theorem proof6 : obligation6 := ⟨True.intro, fun _ _ h a => by linarith [h a]⟩
theorem proof7 : obligation7 := ⟨True.intro, fun _ _ _ x => lie_self x⟩
theorem proof8 : obligation8 := ⟨True.intro, fun _ _ _ hg => hg.comp hg⟩

end TupleNouns.Proofs
