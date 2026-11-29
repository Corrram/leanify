import Verbs.Article
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Proofs of the definitions and claims of `article.tex`

The verbs of the article are Lean definitions (`dominates x y` is `y + 1 ≤ x`), and a claim
with a verb is a statement about them; its proof unfolds them. A verb of the elements of a
type takes the type and its classes as arguments, and a claim about another type uses the
same definition there.

* `definedI : wellDefinedI`: definition `I` makes sense.
* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace Verbs.Proofs
open Verbs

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

/-! ## A verb of two numbers -/

theorem proof0 : obligation0 := ⟨True.intro, by show (3 : ℝ) + 1 ≤ 5; norm_num⟩
theorem proof1 : obligation1 := ⟨True.intro, by show ¬((5 : ℝ) + 1 ≤ 3); norm_num⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  show (3 : ℝ) + 1 ≤ 5 ∧ (4 : ℝ) + 1 ≤ 5 ∧ (3 : ℝ) + 1 ≤ 6 ∧ (4 : ℝ) + 1 ≤ 6
  norm_num⟩
theorem proof3 : obligation3 := ⟨True.intro, fun x y z ⟨h1, h2⟩ => by
  have h1 : y + 1 ≤ x := h1
  have h2 : z + 1 ≤ y := h2
  show z + 1 ≤ x
  linarith⟩
theorem proof4 : obligation4 := ⟨True.intro, fun x => by
  show (1 : ℝ) + 1 ≤ x ↔ 2 ≤ x
  constructor <;> intro h <;> linarith⟩
theorem proof5 : obligation5 := ⟨True.intro, fun x => by show x - 1 + 1 ≤ x; linarith⟩
theorem proof6 : obligation6 := ⟨True.intro, fun x h => by
  have h : x + 1 ≤ x := h
  linarith⟩

/-! ## Every, some and no object -/

theorem proof7 : obligation7 := ⟨True.intro, fun x h => by
  have h : (1 : ℝ) + 1 ≤ x := h
  linarith⟩
/-- A positive integer is at least `1`. -/
theorem proof8 : obligation8 := ⟨True.intro, fun x ⟨⟨k, hk⟩, hx⟩ => by
  show (0 : ℝ) + 1 ≤ x
  subst hk
  have h0 : (0 : ℤ) < k := by exact_mod_cast hx
  have h1 : (1 : ℤ) ≤ k := by omega
  have h2 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
  linarith⟩
theorem proof9 : obligation9 := ⟨True.intro, fun x ⟨_, hx⟩ => by show x + 1 ≤ 3; linarith⟩
theorem proof10 : obligation10 := ⟨True.intro, ⟨8, by show (7 : ℝ) + 1 ≤ 8; norm_num⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, ⟨8, by show (7 : ℝ) + 1 ≤ 8; norm_num⟩⟩
theorem proof12 : obligation12 := ⟨True.intro, fun ⟨x, ⟨_, hx⟩, h⟩ => by
  have h : (7 : ℝ) + 1 ≤ x := h
  linarith⟩
theorem proof13 : obligation13 := ⟨True.intro,
  ⟨1, ⟨⟨1, by norm_num⟩, by norm_num⟩, by show (1 : ℝ) + 1 ≤ 3; norm_num⟩⟩
theorem proof14 : obligation14 := ⟨True.intro, fun x => ⟨x - 1, by show x - 1 + 1 ≤ x; linarith⟩⟩
theorem proof15 : obligation15 := ⟨True.intro, fun ⟨x, h⟩ => by
  have h : x + 1 ≤ x := h x
  linarith⟩
theorem proof16 : obligation16 := ⟨True.intro, fun x h => by
  have h : (1 : ℝ) + 1 ≤ x := h
  show (0 : ℝ) + 1 ≤ x
  linarith⟩
theorem proof17 : obligation17 := ⟨True.intro,
  ⟨3, ⟨3, by norm_num⟩, by show (2 : ℝ) + 1 ≤ 3; norm_num, by show (3 : ℝ) + 1 ≤ 5; norm_num⟩⟩
theorem proof18 : obligation18 := ⟨True.intro, fun x => ⟨x + 1, by show x + 1 ≤ x + 1; exact le_refl _⟩⟩

/-! ## The other forms of the definition -/

theorem proof19 : obligation19 := ⟨True.intro, by show (3 : ℝ) + 2 ≤ 5; norm_num⟩
theorem proof20 : obligation20 := ⟨True.intro, by show ¬((2 : ℝ) + 2 ≤ 3); norm_num⟩
theorem proof21 : obligation21 := ⟨True.intro, fun x y h => by
  have h : y + 2 ≤ x := h
  exact ⟨by show y + 1 ≤ x; linarith, fun he => by linarith⟩⟩
theorem proof22 : obligation22 := ⟨True.intro, fun x y h => by
  have h : y + 2 ≤ x := h
  show y < x
  linarith⟩
theorem proof23 : obligation23 := ⟨True.intro, fun ⟨_, h⟩ => h (by norm_num)⟩
theorem proof24 : obligation24 := ⟨True.intro, by show (0 : ℝ) = 0; rfl⟩
theorem proof25 : obligation25 := ⟨True.intro, by show ¬((1 : ℝ) = 0); norm_num⟩
theorem proof26 : obligation26 := ⟨True.intro, fun x h => ⟨0, by
  have h : x = 0 := h
  rw [h]
  norm_num⟩⟩

/-! ## Verbs of the elements of a type -/

theorem proof27 : obligation27 := ⟨True.intro, fun _ _ _ => rfl⟩
theorem proof28 : obligation28 := ⟨True.intro, fun _ _ _ _ h => Eq.symm h⟩
theorem proof29 : obligation29 := ⟨True.intro, fun _ _ a b => mul_comm a b⟩
theorem proof30 : obligation30 := ⟨True.intro, fun _ _ a => by show a * 1 = 1 * a; simp⟩
theorem proof31 : obligation31 := ⟨True.intro, fun _ _ => ⟨1, fun b => by show 1 * b = b * 1; simp⟩⟩
/-- `a b a⁻¹ = b` exactly if `a b = b a`. -/
theorem proof32 : obligation32 := ⟨True.intro, fun _ _ _ _ => mul_inv_eq_iff_eq_mul⟩
theorem proof33 : obligation33 := ⟨True.intro, fun _ _ _ h b => mul_inv_eq_iff_eq_mul.mpr (h b)⟩
/-- An element with `a² = 1` is its own inverse. -/
theorem proof34 : obligation34 := ⟨True.intro, fun _ _ a ⟨hs, _⟩ => Or.inr (by
  have hs : a ^ 2 = 1 := hs
  exact eq_inv_of_mul_eq_one_left (by rw [← pow_two]; exact hs))⟩
theorem proof35 : obligation35 := ⟨True.intro, fun _ _ a _ => by show a * 1 = 1 * a; simp⟩
theorem proof36 : obligation36 := ⟨True.intro, fun _ _ _ a _ => by simp⟩
/-- A field has no zero divisors. -/
theorem proof37 : obligation37 := ⟨True.intro, fun _ _ _ _ ⟨h, ha⟩ => (mul_eq_zero.mp h).resolve_left ha⟩

/-! ## The verb in its other forms -/

/-- A positive integer is at least `1`. -/
theorem one_le_of_isInt {y : ℝ} (hi : Leanify.Prelude.isInt y) (hy : 0 < y) : 1 ≤ y := by
  obtain ⟨k, hk⟩ := hi
  subst hk
  have h0 : (0 : ℤ) < k := by exact_mod_cast hy
  have h1 : (1 : ℤ) ≤ k := by omega
  exact_mod_cast h1

theorem proof38 : obligation38 := ⟨True.intro, by show (3 : ℝ) + 1 ≤ 5; norm_num⟩
theorem proof39 : obligation39 := ⟨True.intro, by show ¬((5 : ℝ) + 1 ≤ 3); norm_num⟩
theorem proof40 : obligation40 := ⟨True.intro, fun x h => by
  have h : x + 1 ≤ 0 := h
  linarith⟩
theorem proof41 : obligation41 := ⟨True.intro, fun x h => by
  have h : (1 : ℝ) + 1 ≤ x := h
  linarith⟩
theorem proof42 : obligation42 := ⟨True.intro, fun x h => by
  have h : (2 : ℝ) + 1 ≤ x := h
  show (1 : ℝ) + 1 ≤ x
  linarith⟩
theorem proof43 : obligation43 := ⟨True.intro, fun x h => by
  have h : (2 : ℝ) + 1 ≤ x := h
  linarith⟩
theorem proof44 : obligation44 := ⟨True.intro, fun y ⟨hi, hy⟩ => by
  show (0 : ℝ) + 1 ≤ y
  have := one_le_of_isInt hi hy
  linarith⟩
theorem proof45 : obligation45 := ⟨True.intro, fun x => ⟨x + 1, by show x + 1 ≤ x + 1; exact le_refl _⟩⟩
theorem proof46 : obligation46 := ⟨True.intro, fun y ⟨_, hy⟩ h => by
  have h : (0 : ℝ) + 1 ≤ y := h
  linarith⟩
theorem proof47 : obligation47 := ⟨True.intro, fun y ⟨_, hy⟩ h => by
  have h : (0 : ℝ) + 1 ≤ y := h
  linarith⟩
theorem proof48 : obligation48 := ⟨True.intro, ⟨0, fun y ⟨hi, hy⟩ => by
  show (0 : ℝ) + 1 ≤ y
  have := one_le_of_isInt hi hy
  linarith⟩⟩
theorem proof49 : obligation49 := ⟨True.intro, fun _ _ a => by show a * 1 * a⁻¹ = 1; simp⟩
/-- `a b a⁻¹ = b` if `b a = a b`. -/
theorem proof50 : obligation50 := ⟨True.intro, fun _ _ _ _ h => mul_inv_eq_iff_eq_mul.mpr (Eq.symm h)⟩
theorem proof51 : obligation51 := ⟨True.intro, fun _ _ a => by show a * 1 * a⁻¹ = 1; simp⟩
theorem proof52 : obligation52 := ⟨True.intro, fun _ _ _ _ h => mul_inv_eq_iff_eq_mul.mpr (Eq.symm h)⟩

/-! ## Every, some and no object in a longer sentence -/

theorem proof53 : obligation53 := ⟨True.intro, fun x h => by
  have h1 : x + 1 ≤ 1 := h 1 ⟨⟨1, by norm_num⟩, by norm_num⟩
  linarith⟩
theorem proof54 : obligation54 := ⟨True.intro, fun _ ⟨y, _, h⟩ => ⟨y, h⟩⟩
theorem proof55 : obligation55 := ⟨True.intro, fun x h => by
  by_contra hx
  exact h ⟨1, ⟨⟨1, by norm_num⟩, by norm_num⟩, by show x + 1 ≤ 1; linarith⟩⟩
theorem proof56 : obligation56 := ⟨True.intro, fun h => by
  have h : (0 : ℝ) + 1 ≤ 0 := h 0
  linarith⟩
theorem proof57 : obligation57 := ⟨True.intro, fun y ⟨hi, hy⟩ => by
  show (0 : ℝ) + 1 ≤ y
  have := one_le_of_isInt hi hy
  linarith⟩
theorem proof58 : obligation58 := ⟨True.intro, ⟨8, by show (7 : ℝ) + 1 ≤ 8; norm_num⟩⟩
theorem proof59 : obligation59 := ⟨True.intro, fun x h => by
  have h : (1 : ℝ) + 1 ≤ x := h
  linarith⟩
theorem proof60 : obligation60 := ⟨True.intro, ⟨0, fun y ⟨hi, hy⟩ => by
  show (0 : ℝ) + 1 ≤ y
  have := one_le_of_isInt hi hy
  linarith⟩⟩
theorem proof61 : obligation61 := ⟨True.intro, fun H _ => by show (1 : H) ^ 2 = 1; simp⟩
theorem proof62 : obligation62 := ⟨True.intro, fun _ _ a _ => by show a * 1 = 1 * a; simp⟩
theorem proof63 : obligation63 := ⟨True.intro, fun _ _ _ h b => mul_inv_eq_iff_eq_mul.mpr (h b)⟩

/-! ## Neither, and not any -/

theorem proof64 : obligation64 := ⟨True.intro, by
  show ¬((3 : ℝ) + 1 ≤ 1) ∧ ¬((3 : ℝ) + 1 ≤ 2)
  norm_num⟩
theorem proof65 : obligation65 := ⟨True.intro, by
  show ¬((3 : ℝ) + 1 ≤ 1) ∧ ¬((4 : ℝ) + 1 ≤ 1)
  norm_num⟩
theorem proof66 : obligation66 := ⟨True.intro, by
  show ¬((3 : ℝ) + 1 ≤ 1) ∧ ¬((4 : ℝ) + 1 ≤ 1)
  norm_num⟩
theorem proof67 : obligation67 := ⟨True.intro, fun y ⟨_, hy⟩ h => by
  have h : y + 1 ≤ 0 := h
  linarith⟩

end Verbs.Proofs
