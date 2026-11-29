import Types.Article
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Proofs of the definitions and claims of `article.tex`

Almost every claim of the article is about a type that a sentence binds, so its statement is
the one the translator writes in Mathlib's words (`Types/Statements.lean` compares each with the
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

/-! ## Maps -/

theorem proof30 : obligation30 := ⟨trivial, fun _ _ _ _ hf _ hg => hg.comp hf⟩
theorem proof31 : obligation31 := ⟨trivial, fun _ _ _ h => ⟨h.1, h.2⟩⟩
theorem proof32 : obligation32 := ⟨trivial, fun _ _ f A B y => by rw [Set.image_union, Set.mem_union]⟩
theorem proof33 : obligation33 := ⟨trivial, fun _ _ _ _ _ _ => Iff.rfl⟩
theorem proof34 : obligation34 := ⟨trivial, fun _ _ f _ _ h x hx => (h (f x)).2 ⟨x, hx, rfl⟩⟩
theorem proof35 : obligation35 := ⟨trivial, fun _ _ _ _ _ h y hy => by
  obtain ⟨x, _, rfl⟩ := (h y).1 hy
  exact ⟨x, trivial, rfl⟩⟩
theorem proof36 : obligation36 := ⟨trivial, fun _ _ _ _ _ => continuous_def⟩
theorem proof37 : obligation37 := ⟨trivial, fun _ _ _ _ _ hf _ hK => hK.image hf⟩
theorem proof38 : obligation38 := ⟨trivial, fun _ _ _ _ _ _ _ hf _ hg => hg.comp hf⟩
theorem proof39 : obligation39 := ⟨trivial, fun _ _ _ _ _ h => h.continuous⟩
theorem proof40 : obligation40 := ⟨trivial, fun _ _ _ _ _ h => h.isOpenMap⟩
/-- A continuous function on a nonempty compact space has a maximum. -/
theorem proof41 : obligation41 := ⟨trivial, fun _ _ _ _ _ hf => by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  exact ⟨x, fun y => isMaxOn_iff.1 hx y (Set.mem_univ y)⟩⟩
theorem proof42 : obligation42 := ⟨trivial, fun _ _ _ _ _ h => h.injective⟩
theorem proof43 : obligation43 := ⟨trivial, fun _ _ _ _ _ h x y => h.dist_eq x y⟩

/-! A homomorphism is the map of one of Mathlib's, whose lemmas prove the claims. -/

theorem proof44 : obligation44 := ⟨trivial, fun _ _ _ _ _ ⟨ψ, h⟩ => by subst h; exact map_one ψ⟩
theorem proof45 : obligation45 := ⟨trivial, fun _ _ _ _ _ ⟨ψ, h⟩ x => by subst h; exact map_inv ψ x⟩
theorem proof46 : obligation46 := ⟨trivial, fun _ _ _ _ _ _ _ ⟨a, ha⟩ _ ⟨b, hb⟩ =>
  ⟨b.comp a, by subst ha hb; rfl⟩⟩
/-- A homomorphism of groups is injective exactly when its kernel is trivial. The kernel is
meant for a homomorphism, which `φ` is. -/
theorem proof47 : obligation47 := ⟨fun _ _ _ _ _ h _ => h, fun _ _ _ _ _ ⟨ψ, h⟩ => by
  subst h
  constructor
  · intro hinj x
    exact ⟨fun hx => hinj (hx.trans (map_one ψ).symm), fun hx => by rw [hx, map_one]⟩
  · intro h
    exact (injective_iff_map_eq_one ψ).2 fun a ha => (h a).1 ha⟩
theorem proof48 : obligation48 := ⟨trivial, fun _ _ _ _ _ ⟨ψ, h⟩ x y => by subst h; exact map_add ψ x y⟩

/-! ## The scope of a phrase after an equivalence -/

theorem proof49 : obligation49 := ⟨trivial, fun x => ⟨fun h y => by linarith, fun h => by have := h 0; linarith⟩⟩
theorem proof50 : obligation50 := ⟨trivial, fun x y z => ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-! ## Sets given by their elements -/

theorem defined1 : wellDefined1 := trivial
theorem defined2 : wellDefined2 := trivial
theorem proof51 : obligation51 := ⟨trivial, fun _ _ _ _ => Or.inl rfl⟩
theorem proof52 : obligation52 := ⟨trivial, fun _ _ _ _ => Or.inr rfl⟩
theorem proof53 : obligation53 := ⟨trivial, fun _ _ _ h => (h 1).2 rfl⟩
theorem proof54 : obligation54 := ⟨trivial, fun _ _ => Or.inl rfl⟩

end Types.Proofs
