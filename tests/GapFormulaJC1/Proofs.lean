import GapFormulaJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapFormulaJC1.Proofs
open GapFormulaJC1 Leanify.Types

-- l5atomic
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X φ h; exact h.isQF⟩

-- l5qf
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X φ h; exact h.isUniversal⟩

-- l5qf
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X φ h; exact h.isExistential⟩

-- l5prenex
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X φ h
  have : ∀ {L : FirstOrder.Language.{0, 0}} {n : ℕ} {φ : L.BoundedFormula X n}, φ.IsExistential → φ.IsPrenex := by
    intro L n φ h; induction h with
    | of_isQF h => exact .of_isQF h
    | ex _ ih => exact .ex ih
  exact this h⟩

-- l5toprenex
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X φ; exact FirstOrder.Language.BoundedFormula.toPrenex_isPrenex _⟩

-- l5equivalent
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X ⟨L, T⟩ ⟨L1, φ⟩ _ h rfl; dsimp only at h; subst h; exact ⟨rfl, rfl, fun M v xs => by rw [FirstOrder.Language.BoundedFormula.realize_iff, FirstOrder.Language.BoundedFormula.realize_toPrenex]⟩⟩

-- l5iff
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro X ⟨L, T⟩ ⟨L1, φ⟩ ⟨L2, ψ⟩; constructor
  · rintro ⟨h, k, e⟩; cases h; cases k; exact ⟨⟨rfl, rfl, e.mp⟩, ⟨rfl, rfl, e.mpr⟩⟩
  · rintro ⟨⟨h, k, e⟩, ⟨_, _, e1⟩⟩; cases h; cases k; exact ⟨rfl, rfl, FirstOrder.Language.Theory.imp_antisymm e e1⟩⟩

-- l5follow
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro X ⟨L, T⟩ ⟨L1, φ⟩ ⟨L2, ψ⟩ ⟨⟨h, k⟩, h1, h2, e⟩; dsimp only at h h2; subst h h2; exact ⟨rfl, fun M v xs => (FirstOrder.Language.BoundedFormula.realize_imp.1 (e M v xs)) (k M v xs)⟩⟩

-- l5equation
theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; intro X t φ; rfl, by
  unfold claim8; rintro X ⟨L, t⟩ _ rfl; rw [dite_eq_left rfl]; classical
  have : ∀ s : L.Term X, (s.relabel (Sum.inl : X → X ⊕ Fin 0)).varFinsetLeft = s.varFinset := by
    intro s; induction s with
    | var a => rfl
    | func f ts ih => simp [FirstOrder.Language.Term.relabel, FirstOrder.Language.Term.varFinsetLeft, FirstOrder.Language.Term.varFinset, ih]
  ext x; simp [FirstOrder.Language.Term.equal, FirstOrder.Language.Term.bdEqual, FirstOrder.Language.BoundedFormula.freeVarFinset, this]⟩

-- l5equation
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; intro X t φ; rfl, by
  unfold claim9; rintro X ⟨L, t⟩ _ rfl; rw [dite_eq_left rfl]; exact .equal _ _⟩

-- l5relabel
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; rintro X Y M _ f v _ rfl ⟨L, t⟩ _ y rfl ⟨h, k⟩; refine ⟨h, ?_⟩; let := QCStrAs M L h; exact (FirstOrder.Language.Term.realize_relabel (t := t)).trans k⟩

-- l5model
theorem proof11 : obligation11 := ⟨by
  unfold meaningful11; intro M _ T σ; rfl, by
  unfold claim11; rintro M _ _ ⟨L, σ⟩ ⟨rfl, h, k⟩; dsimp only at h; subst h; exact ⟨rfl, rfl, k⟩⟩

-- l5negation
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; rintro M _ ⟨L, σ⟩ ⟨-, h, k⟩ ⟨-, h1, k1⟩; dsimp only at h; subst h; exact FirstOrder.Language.Sentence.realize_not M |>.1 k1 k⟩

-- l5closure
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; rintro X M _ v ⟨L, φ⟩ ⟨h, k⟩; dsimp only at h; subst h; classical
  refine ⟨rfl, rfl, ?_⟩; dsimp only at k ⊢
  have := (FirstOrder.Language.Formula.realize_exClosure (M := M) φ).2 ⟨fun a => v a,
    (FirstOrder.Language.BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id) (v := fun a => v a) (v' := v) (fun _ => rfl)).2 k⟩
  convert this⟩

-- t5final
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; rintro X Q M w q hq ⟨c, hc, rfl⟩; let : Inhabited X := ⟨M.blank⟩; let : Inhabited Q := ⟨M.start⟩;
  have h : c.Tape.right₀ ∈ Turing.TM0.eval M.machine w := Part.mem_map _ (StateTransition.mem_eval.2 ⟨hc, by
    obtain ⟨q, T⟩ := c; have := hq T.1; simp only [Turing.TM0.step]; change Option.map _ (M.step q T.1) = none; rw [this]; rfl⟩)
  exact Part.dom_iff_mem.2 ⟨_, h⟩⟩

-- t5start
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; rintro X Q M w _ rfl; exact ⟨_, Relation.ReflTransGen.refl, rfl⟩⟩

-- t5computes
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; rintro X Q M u w h; exact Part.dom_iff_mem.2 ⟨_, h⟩⟩

-- t5supports
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; rintro X Q M w q S ⟨h, c, hc, rfl⟩; let : Inhabited X := ⟨M.blank⟩; let : Inhabited Q := ⟨M.start⟩;
  have : ∀ c, Turing.TM0.Reaches M.machine (Turing.TM0.init w) c → c.q ∈ S := by
    intro c hc; induction hc with
    | refl => exact h.1
    | tail _ k ih => exact Turing.TM0.step_supports M.machine h k ih
  exact this c hc⟩

end GapFormulaJC1.Proofs
