import TypeDefs.Article
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Ring.PUnit
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.Compact

/-! # Proofs of the definitions and claims of `article.tex`

Every claim of the article is about a type that a sentence binds, so its statement is the
one the translator writes (`TypeDefs/Statements.lean` compares each with the statement
written by hand). The definitions of the article are Lean definitions that take their types
and classes as arguments; a claim about another type uses the same definition there, and
its proof unfolds it.

* `definedI : wellDefinedI`: definition `I` makes sense.
* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace TypeDefs.Proofs
open TypeDefs

/-! The definitions ask nothing to be defined. -/

theorem defined0 : wellDefined0 := True.intro
theorem defined1 : wellDefined1 := True.intro
theorem defined2 : wellDefined2 := True.intro
theorem defined3 : wellDefined3 := True.intro
theorem defined4 : wellDefined4 := True.intro
theorem defined5 : wellDefined5 := True.intro
theorem defined6 : wellDefined6 := True.intro
theorem defined7 : wellDefined7 := True.intro
theorem defined8 : wellDefined8 := True.intro
theorem defined9 : wellDefined9 := True.intro

/-! ## A notion of the elements of a group -/

theorem proof0 : obligation0 := ⟨True.intro, fun _ _ h => by simp⟩
/-- `central h` is `∀ k, Commute h k`. -/
theorem proof1 : obligation1 := ⟨True.intro, fun _ _ h hc k => (Commute.inv_left (show Commute h k from hc k)).eq⟩
theorem proof2 : obligation2 := ⟨True.intro, fun _ _ a h => mul_comm a h⟩
theorem proof3 : obligation3 := ⟨True.intro, fun _ _ _ _ _ ⟨⟨ψ, hψ⟩, hs⟩ g hg k => by
  subst hψ
  obtain ⟨x, rfl⟩ := hs k
  rw [← map_mul, ← map_mul, hg x]⟩
theorem proof4 : obligation4 := ⟨True.intro, fun _ _ h hn he => hn (by subst he; intro k; simp)⟩

/-! ## Functions of the elements -/

theorem proof5 : obligation5 := ⟨True.intro, fun _ _ h => by show h * h * h⁻¹ * h⁻¹ = 1; simp⟩
theorem proof6 : obligation6 := ⟨True.intro, fun _ _ a b => by show a * b * a⁻¹ * b⁻¹ = 1; rw [mul_comm a b]; simp⟩
theorem proof7 : obligation7 := ⟨True.intro, fun _ _ y r hr => by show dist y y < r; simpa using hr⟩

/-! ## Notions of a type -/

theorem proof8 : obligation8 := ⟨True.intro, fun _ _ ht g h => (ht g).trans (ht h).symm⟩
theorem proof9 : obligation9 := ⟨True.intro, fun _ _ ht h k => by rw [ht h, ht k]⟩
theorem proof10 : obligation10 := ⟨True.intro, fun _ _ hn => not_forall.mp hn⟩
theorem proof11 : obligation11 := ⟨True.intro, fun _ _ h x hx => (h x).symm.trans hx⟩
theorem proof12 : obligation12 := ⟨True.intro, fun _ _ h x => by rw [pow_succ, h x, ← pow_two, h x]⟩
theorem proof13 : obligation13 := ⟨True.intro, fun _ _ hd x hx => by
  rcases hd x x (by rw [← pow_two]; exact hx) with h | h <;> exact h⟩
/-- A field has no zero divisors. -/
theorem proof14 : obligation14 := ⟨True.intro, fun _ _ _ _ h => mul_eq_zero.mp h⟩
theorem proof15 : obligation15 := ⟨True.intro, fun _ _ hd x hx => by
  rcases hd x x (by rw [← pow_two]; exact hx) with h | h <;> exact h⟩

/-! ## Properties of a type that are classes: Mathlib's instances -/

theorem proof16 : obligation16 := ⟨True.intro, fun _ _ => inferInstance⟩
theorem proof17 : obligation17 := ⟨True.intro, fun _ _ _ => inferInstance⟩
theorem proof18 : obligation18 := ⟨True.intro, fun _ _ _ _ hK => hK.isClosed⟩

/-! ## Notions of subsets and of maps -/

theorem proof19 : obligation19 := ⟨True.intro, fun _ _ _ h => ⟨h.2.isOpen_compl, h.1.isClosed_compl⟩⟩
/-- A short map is Lipschitz with constant `1`. -/
theorem proof20 : obligation20 := ⟨True.intro, fun _ _ _ _ _ h =>
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using h x y).continuous⟩
theorem proof21 : obligation21 := ⟨True.intro, fun _ _ _ _ _ hf x y => (hf.dist_eq x y).le⟩

/-! ## Wordings -/

theorem proof22 : obligation22 := ⟨True.intro, fun _ _ _ _ h => by rw [h]⟩
theorem proof23 : obligation23 := ⟨True.intro, fun _ _ _ hx => mul_inv_cancel₀ hx⟩

/-! ## A notion with an object before its name: `stable g h` is `h * g = g * h` -/

theorem proof24 : obligation24 := ⟨True.intro, fun _ _ _ => rfl⟩
theorem proof25 : obligation25 := ⟨True.intro, fun _ _ a => by show a * 1 = 1 * a; simp⟩
theorem proof26 : obligation26 := ⟨True.intro, fun _ _ a x h => (Commute.inv_left (show Commute a x from h)).eq⟩
theorem proof27 : obligation27 := ⟨True.intro, fun _ _ x => by show 1 * x = x * 1; simp⟩
theorem proof28 : obligation28 := ⟨True.intro, fun _ _ a b => mul_comm b a⟩

/-! ## What the structure of a type is said to be -/

theorem proof29 : obligation29 := ⟨True.intro, fun _ _ ht a b => by rw [ht a, ht b]⟩
/-- A group in which every square is `1` is abelian: every element is its own inverse. -/
theorem proof30 : obligation30 := ⟨True.intro, fun G _ h a b => by
  have inv : ∀ g : G, g⁻¹ = g := fun g => by
    have h2 : g * g = 1 := by rw [← pow_two]; exact h g
    exact (eq_inv_of_mul_eq_one_left h2).symm
  calc a * b = (a * b)⁻¹ := (inv (a * b)).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [inv b, inv a]⟩
theorem proof31 : obligation31 := ⟨True.intro, fun _ _ a b => mul_comm a b⟩
theorem proof32 : obligation32 := ⟨True.intro, fun _ _ h => by
  by_contra hne
  exact h fun a b => by
    have ha : a = 1 := by by_contra ha; exact hne ⟨a, ha⟩
    have hb : b = 1 := by by_contra hb; exact hne ⟨b, hb⟩
    rw [ha, hb]⟩

/-! ## A type without a letter -/

theorem defined10 : wellDefined10 := True.intro
/-- The group with one element. -/
theorem proof33 : obligation33 := ⟨True.intro, ⟨PUnit, inferInstance, fun _ => rfl⟩⟩
/-- The units of the integers: `-1` is not `1`. -/
theorem proof34 : obligation34 := ⟨True.intro, ⟨ℤˣ, inferInstance, fun h => absurd (h (-1)) (by decide)⟩⟩
theorem proof35 : obligation35 := ⟨True.intro, fun h => absurd (h ℤˣ (-1)) (by decide)⟩
/-- The ring with one element. -/
theorem proof36 : obligation36 := ⟨True.intro, ⟨PUnit, inferInstance, fun _ => rfl⟩⟩
theorem proof37 : obligation37 := ⟨True.intro, ⟨PUnit, inferInstance, fun _ => rfl⟩⟩
/-- In a field `1` is not `0`. -/
theorem proof38 : obligation38 := ⟨True.intro, fun ⟨_, _, h⟩ => one_ne_zero (h 1)⟩

end TypeDefs.Proofs
