import Types.Article
import Mathlib.Tactic.Ring

/-! # Proofs of the definitions and claims of `article.tex`

Every claim of the article is about a type that a sentence binds, so its statement is the
one the translator writes in Mathlib's words (`Types/Statements.lean` compares each with the
statement written by hand), and its proof is Mathlib's lemma.

* `definedI : wellDefinedI`: definition `I` makes sense.
* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace Types.Proofs
open Types

/-- `central` asks nothing to be defined. -/
theorem defined0 : wellDefined0 := trivial

/-! ## Groups -/

theorem proof0 : obligation0 := ⟨trivial, fun _ _ g h => mul_inv_rev g h⟩
theorem proof1 : obligation1 := ⟨trivial, fun _ _ g => mul_one g⟩
theorem proof2 : obligation2 := ⟨trivial, fun _ _ g => mul_inv_cancel g⟩
theorem proof3 : obligation3 := ⟨trivial, fun _ _ g => pow_two g⟩
theorem proof4 : obligation4 := ⟨trivial, fun _ _ g => (inv_pow g 2).symm⟩
theorem proof5 : obligation5 := ⟨trivial, fun _ _ g h => mul_comm g h⟩
theorem proof6 : obligation6 := ⟨trivial, fun _ _ g => inv_mul_cancel g⟩
theorem proof7 : obligation7 := ⟨trivial, fun _ _ => ⟨1, fun g => one_mul g⟩⟩
theorem proof8 : obligation8 := ⟨trivial, fun _ _ _ g => mul_one g⟩
theorem proof9 : obligation9 := ⟨trivial, fun _ _ g => mul_one g⟩
theorem proof10 : obligation10 := ⟨trivial, fun _ _ h => mul_one h⟩

/-! ## Rings and fields -/

theorem proof11 : obligation11 := ⟨trivial, fun _ _ a b => add_sq a b⟩
theorem proof12 : obligation12 := ⟨trivial, fun _ _ a b => by rw [mul_add, mul_one]⟩
theorem proof13 : obligation13 := ⟨trivial, fun _ _ a => sub_self a⟩
theorem proof14 : obligation14 := ⟨trivial, fun _ _ _ hx => mul_inv_cancel₀ hx⟩

/-! ## Topological spaces -/

theorem proof15 : obligation15 := ⟨trivial, fun _ _ _ hU _ hV => hU.inter hV⟩
theorem proof16 : obligation16 := ⟨trivial, fun _ _ => isOpen_univ⟩
theorem proof17 : obligation17 := ⟨trivial, fun _ _ _ => isClosed_closure⟩
theorem proof18 : obligation18 := ⟨trivial, fun _ _ _ => isOpen_compl_iff.symm⟩
theorem proof19 : obligation19 := ⟨trivial, fun _ _ _ _ _ hK => hK.isCompact⟩
theorem proof20 : obligation20 := ⟨trivial, fun _ _ h _ hK => by
  have : CompactSpace _ := ⟨h⟩
  exact hK.isCompact⟩

/-! ## Two topologies on one set -/

theorem proof21 : obligation21 := ⟨trivial, fun _ _ _ U hU h => h U hU⟩
theorem proof22 : obligation22 := ⟨trivial, fun _ _ _ h => le_antisymm h.1 h.2⟩
theorem proof23 : obligation23 := ⟨trivial, fun _ τ _ => @isClosed_closure _ τ _⟩

/-! ## Metric spaces -/

theorem proof24 : obligation24 := ⟨trivial, fun _ _ x y => dist_comm x y⟩
theorem proof25 : obligation25 := ⟨trivial, fun _ _ x y z => dist_triangle x y z⟩

/-! ## The notion of the article -/

theorem proof26 : obligation26 := ⟨trivial, fun _ _ h => by simp⟩

/-! ## Wordings -/

theorem proof27 : obligation27 := ⟨trivial, fun _ _ _ h => h⟩
theorem proof28 : obligation28 := ⟨trivial, fun _ _ _ _ h => h.1⟩
theorem proof29 : obligation29 := ⟨trivial, fun _ τ h K hK => @IsCompact.isClosed _ τ h K hK⟩

end Types.Proofs
