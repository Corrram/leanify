import TypeMaps.Article
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Order.Bounds.Basic

/-! # Proofs of the definitions and claims of `article.tex`

Almost every claim of the article is about a type that a sentence binds, so its statement is
the one the translator writes in Mathlib's words (`TypeMaps/Statements.lean` compares each
with the statement written by hand), and its proof is Mathlib's lemma.

* `definedI : wellDefinedI`: definition `I` makes sense.
* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace TypeMaps.Proofs
open TypeMaps

/-! ## Maps -/

theorem proof0 : obligation0 := ⟨trivial, fun _ _ _ _ hf _ hg => hg.comp hf⟩
theorem proof1 : obligation1 := ⟨trivial, fun _ _ _ h => ⟨h.1, h.2⟩⟩
theorem proof2 : obligation2 := ⟨trivial, fun _ _ f A B y => by rw [Set.image_union, Set.mem_union]⟩
theorem proof3 : obligation3 := ⟨trivial, fun _ _ _ _ _ _ => Iff.rfl⟩
theorem proof4 : obligation4 := ⟨trivial, fun _ _ f _ _ h x hx => (h (f x)).2 ⟨x, hx, rfl⟩⟩
theorem proof5 : obligation5 := ⟨trivial, fun _ _ _ _ _ h y hy => by
  obtain ⟨x, _, rfl⟩ := (h y).1 hy
  exact ⟨x, trivial, rfl⟩⟩
theorem proof6 : obligation6 := ⟨trivial, fun _ _ _ _ _ => continuous_def⟩
theorem proof7 : obligation7 := ⟨trivial, fun _ _ _ _ _ hf _ hK => hK.image hf⟩
theorem proof8 : obligation8 := ⟨trivial, fun _ _ _ _ _ _ _ hf _ hg => hg.comp hf⟩
theorem proof9 : obligation9 := ⟨trivial, fun _ _ _ _ _ h => h.continuous⟩
theorem proof10 : obligation10 := ⟨trivial, fun _ _ _ _ _ h => h.isOpenMap⟩
/-- A continuous function on a nonempty compact space has a maximum. -/
theorem proof11 : obligation11 := ⟨trivial, fun _ _ _ _ _ hf => by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  exact ⟨x, fun y => isMaxOn_iff.1 hx y (Set.mem_univ y)⟩⟩
theorem proof12 : obligation12 := ⟨trivial, fun _ _ _ _ _ h => h.injective⟩
theorem proof13 : obligation13 := ⟨trivial, fun _ _ _ _ _ h x y => h.dist_eq x y⟩

/-! A homomorphism is the map of one of Mathlib's, whose lemmas prove the claims. -/

theorem proof14 : obligation14 := ⟨trivial, fun _ _ _ _ _ ⟨ψ, h⟩ => by subst h; exact map_one ψ⟩
theorem proof15 : obligation15 := ⟨trivial, fun _ _ _ _ _ ⟨ψ, h⟩ x => by subst h; exact map_inv ψ x⟩
theorem proof16 : obligation16 := ⟨trivial, fun _ _ _ _ _ _ _ ⟨a, ha⟩ _ ⟨b, hb⟩ =>
  ⟨b.comp a, by subst ha hb; rfl⟩⟩
/-- A homomorphism of groups is injective exactly when its kernel is trivial. The kernel is
meant for a homomorphism, which `φ` is. -/
theorem proof17 : obligation17 := ⟨fun _ _ _ _ _ h _ => h, fun _ _ _ _ _ ⟨ψ, h⟩ => by
  subst h
  constructor
  · intro hinj x
    exact ⟨fun hx => hinj (hx.trans (map_one ψ).symm), fun hx => by rw [hx, map_one]⟩
  · intro h
    exact (injective_iff_map_eq_one ψ).2 fun a ha => (h a).1 ha⟩
theorem proof18 : obligation18 := ⟨trivial, fun _ _ _ _ _ ⟨ψ, h⟩ x y => by subst h; exact map_add ψ x y⟩

/-! ## The scope of a phrase after an equivalence -/

theorem proof19 : obligation19 := ⟨trivial, fun x => ⟨fun h y => by linarith, fun h => by have := h 0; linarith⟩⟩
theorem proof20 : obligation20 := ⟨trivial, fun x y z => ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-! ## Sets given by their elements -/

theorem defined0 : wellDefined0 := trivial
theorem defined1 : wellDefined1 := trivial
theorem proof21 : obligation21 := ⟨trivial, fun _ _ _ _ => Or.inl rfl⟩
theorem proof22 : obligation22 := ⟨trivial, fun _ _ _ _ => Or.inr rfl⟩
theorem proof23 : obligation23 := ⟨trivial, fun _ _ _ h => (h 1).2 rfl⟩
theorem proof24 : obligation24 := ⟨trivial, fun _ _ => Or.inl rfl⟩

/-! ## Normed and inner product spaces -/

theorem proof25 : obligation25 := ⟨trivial, fun _ _ _ x y => norm_add_le x y⟩
theorem proof26 : obligation26 := ⟨trivial, fun _ _ _ x c => by rw [norm_smul, Real.norm_eq_abs]⟩
theorem proof27 : obligation27 := ⟨trivial, fun _ _ _ _ => norm_eq_zero⟩
theorem proof28 : obligation28 := ⟨trivial, fun _ _ _ _ x y => dist_eq_norm x y⟩
theorem proof29 : obligation29 := ⟨trivial, fun _ _ _ _ x => dist_zero_right x⟩
theorem proof30 : obligation30 := ⟨trivial, fun _ _ _ x y => abs_real_inner_le_norm x y⟩
theorem proof31 : obligation31 := ⟨trivial, fun _ _ _ x y => real_inner_comm y x⟩
theorem proof32 : obligation32 := ⟨trivial, fun _ _ _ _ x => real_inner_self_eq_norm_sq x⟩
theorem proof33 : obligation33 := ⟨trivial, fun _ _ _ _ _ _ _ h x y => h.map_add x y⟩
theorem proof34 : obligation34 := ⟨trivial, fun _ _ _ _ _ _ _ h x => h.map_smul 2 x⟩

/-! ## Ordered sets -/

theorem proof35 : obligation35 := ⟨trivial, fun _ _ _ _ h => le_antisymm h.1 h.2⟩
theorem proof36 : obligation36 := ⟨trivial, fun _ _ x y => le_total x y⟩
theorem proof37 : obligation37 := ⟨trivial, fun _ _ _ _ => lt_iff_le_and_ne⟩
theorem proof38 : obligation38 := ⟨trivial, fun _ _ _ _ hx _ hy => hx.unique hy⟩
theorem proof39 : obligation39 := ⟨trivial, fun _ _ _ _ h => h.2⟩
theorem proof40 : obligation40 := ⟨trivial, fun _ _ _ x h => ⟨x, h.2⟩⟩
theorem proof41 : obligation41 := ⟨trivial, fun _ _ _ _ _ _ _ hf _ hg => hg.comp hf⟩
theorem proof42 : obligation42 := ⟨trivial, fun _ _ _ _ _ => dist_nonneg⟩

/-! ## Notions of two objects -/

theorem defined2 : wellDefined2 := trivial
theorem defined3 : wellDefined3 := trivial
theorem proof43 : obligation43 := ⟨trivial, fun _ _ _ _ h => h⟩
theorem proof44 : obligation44 := ⟨trivial, fun _ _ _ => ⟨1, by simp⟩⟩

/-! ## Two types in a relation -/

/-- A bijective homomorphism of groups is an isomorphism. -/
theorem proof45 : obligation45 := ⟨trivial, fun _ _ _ _ _ ⟨⟨ψ, hψ⟩, hb⟩ =>
  ⟨MulEquiv.ofBijective ψ (by rw [hψ]; exact hb)⟩⟩
theorem proof46 : obligation46 := ⟨trivial, fun _ _ _ _ ⟨e⟩ => ⟨e.symm⟩⟩
theorem proof47 : obligation47 := ⟨trivial, fun _ _ => ⟨RingEquiv.refl _⟩⟩
/-- The image of a compact space under a homeomorphism onto `Y` is `Y`. -/
theorem proof48 : obligation48 := ⟨trivial, fun _ _ _ _ ⟨⟨e⟩, hX⟩ => by
  have h := hX.image e.continuous
  rwa [Set.image_univ, e.surjective.range_eq] at h⟩
theorem proof49 : obligation49 := ⟨trivial, fun _ _ _ _ ⟨e⟩ => ⟨e.toHomeomorph⟩⟩
theorem proof50 : obligation50 := ⟨trivial, fun _ _ _ _ _ _ _ _ ⟨e⟩ => ⟨e.symm⟩⟩
theorem proof51 : obligation51 := ⟨trivial, fun _ _ _ _ _ _ ⟨⟨e⟩, ⟨f⟩⟩ => ⟨e.trans f⟩⟩

end TypeMaps.Proofs
