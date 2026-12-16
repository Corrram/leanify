import GapDeviceJE3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE3.Proofs
open GapDeviceJE3 Leanify.Types CategoryTheory

theorem je_nat {x : ℝ} (h : Leanify.Prelude.isInt x ∧ 0 ≤ x) : Leanify.Prelude.isNat x := by
  obtain ⟨⟨k, rfl⟩, h0⟩ := h
  exact ⟨k.toNat, by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast h0)⟩
theorem je_floor_succ {m n : ℝ} (h : n = m + 1) : ⌊m⌋ + 1 = ⌊n⌋ := by rw [h, Int.floor_add_one]
macro "je_m" : tactic => `(tactic| (
  intros
  repeat' first | refine And.intro ?_ ?_ | intro _
  all_goals first
    | assumption
    | exact je_nat (by assumption)
    | exact je_nat (And.left (by assumption))
    | exact And.left (by assumption)
    | exact And.right (by assumption)
    | exact ⟨0, by simp⟩
    | (simp_all; done)
    | linarith
    | infer_instance))

theorem je_wp {C : Type} [CategoryTheory.Category.{0} C] {ι : Type} [Unique ι] {X Y : C} (f : X ⟶ Y)
    [Limits.HasWidePullback.{0} Y (fun _ : ι => X) fun _ => f] :
    Nonempty (Limits.widePullback.{0} Y (fun _ : ι => X) (fun _ => f) ≅ X) :=
  ⟨{ hom := Limits.WidePullback.π (fun _ : ι => f) default
     inv := Limits.WidePullback.lift f (fun _ => 𝟙 X) (fun _ => Category.id_comp f)
     hom_inv_id := by
       apply Limits.WidePullback.hom_ext
       · intro j; obtain rfl : j = default := Subsingleton.elim _ _
         rw [Category.assoc, Limits.WidePullback.lift_π, Category.comp_id, Category.id_comp]
       · rw [Category.assoc, Limits.WidePullback.lift_base, Limits.WidePullback.π_arrow, Category.id_comp]
     inv_hom_id := Limits.WidePullback.lift_π _ _ _ _ _ }⟩
theorem je_wpo {C : Type} [CategoryTheory.Category.{0} C] {ι : Type} [Unique ι] {X Y : C} (f : X ⟶ Y)
    [Limits.HasWidePushout.{0} X (fun _ : ι => Y) fun _ => f] :
    Nonempty (Limits.widePushout.{0} X (fun _ : ι => Y) (fun _ => f) ≅ Y) :=
  ⟨{ hom := Limits.WidePushout.desc f (fun _ => 𝟙 Y) (fun _ => Category.comp_id f)
     inv := Limits.WidePushout.ι (fun _ : ι => f) default
     hom_inv_id := by
       apply Limits.WidePushout.hom_ext
       · intro j; obtain rfl : j = default := Subsingleton.elim _ _
         rw [← Category.assoc, Limits.WidePushout.ι_desc, Category.id_comp, Category.comp_id]
       · rw [← Category.assoc, Limits.WidePushout.head_desc]
         exact (Limits.WidePushout.arrow_ι (fun _ : ι => f) default).trans (Category.comp_id _).symm
     inv_hom_id := Limits.WidePushout.ι_desc _ _ _ _ _ }⟩

/- cechdrop -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; intro C _ X Y f S h e; subst e; have h' : JEHasCechNerveOf f := h; rw [dite_eq_left h']; rw [dite_eq_left h']; exact ⟨Iso.refl _⟩⟩
/- cechpoint -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; intro C _ X Y f S h e; subst e; have h' : JEHasCechNerveOf f := h; rw [dite_eq_left h']; exact ⟨Iso.refl _⟩⟩
/- cechzero -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; intro C _ X Y f S h e; subst e; have h' : JEHasCechNerveOf f := h; rw [dite_eq_left h']; rw [Nat.floor_zero]; have := h 0; have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  exact je_wp f⟩
/- conervedrop -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; intro C _ X Y f S h e; subst e; have h' : JEHasCechConerveOf f := h; rw [dite_eq_left h']; rw [dite_eq_left h']; exact ⟨Iso.refl _⟩⟩
/- conervepoint -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; je_m, by
  unfold claim4; intro C _ X Y f S h e; subst e; have h' : JEHasCechConerveOf f := h; rw [dite_eq_left h']; exact ⟨Iso.refl _⟩⟩
/- conervezero -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; je_m, by
  unfold claim5; intro C _ X Y f S h e; subst e; have h' : JEHasCechConerveOf f := h; rw [dite_eq_left h']; rw [Nat.floor_zero]; have := h 0; have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  exact je_wpo f⟩
/- augeq -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; je_m, by
  unfold claim6; intro n hn i hi j hj C _ X S P Q R d e a; rintro rfl h1 h2 h3; cases h1; cases h2; cases h3; exact (X.hom.naturality (SimplexCategory.δ (Fin.ofNat (⌊n⌋₊ + 2) ⌊i⌋₊)).op).trans (X.hom.naturality (SimplexCategory.δ (Fin.ofNat (⌊n⌋₊ + 2) ⌊j⌋₊)).op).symm⟩
/- coaugeq -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; je_m, by
  unfold claim7; intro n hn i hi j hj C _ Y S P Q R a d e; rintro rfl h1 h2 h3; cases h1; cases h2; cases h3; exact (Y.hom.naturality (SimplexCategory.δ (Fin.ofNat (⌊n⌋₊ + 2) ⌊i⌋₊))).symm.trans (Y.hom.naturality (SimplexCategory.δ (Fin.ofNat (⌊n⌋₊ + 2) ⌊j⌋₊)))⟩

end GapDeviceJE3.Proofs
