import TypeModules.Article
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Equiv

/-! # Proofs of the definitions and claims of `article.tex`

Every claim of the article is about types that a sentence binds, a ring or a field and
modules or vector spaces over it, so its statement is the one the translator writes in
Mathlib's words (`TypeModules/Statements.lean` compares each with the statement written by
hand), and its proof is Mathlib's lemma.

* `definedI : wellDefinedI`: definition `I` makes sense.
* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace TypeModules.Proofs
open TypeModules Leanify.Types

/-- `spanning` asks nothing to be defined. -/
theorem defined0 : wellDefined0 := True.intro

/-! ## Scalars and vectors -/

theorem proof0 : obligation0 := ⟨True.intro, fun _ _ _ _ _ a v w => smul_add a v w⟩
theorem proof1 : obligation1 := ⟨True.intro, fun _ _ _ _ _ r s m => add_smul r s m⟩
theorem proof2 : obligation2 := ⟨True.intro, fun _ _ _ _ _ m => one_smul _ m⟩
theorem proof3 : obligation3 := ⟨True.intro, fun _ _ _ _ _ a b v => mul_smul a b v⟩
theorem proof4 : obligation4 := ⟨True.intro, fun _ _ _ _ _ v => zero_smul _ v⟩
theorem proof5 : obligation5 := ⟨True.intro, fun _ _ _ v => two_smul ℝ v⟩

/-! ## Linear maps -/

theorem proof6 : obligation6 := ⟨True.intro, fun _ _ _ _ _ _ _ _ _ h => h.map_zero⟩
theorem proof7 : obligation7 := ⟨True.intro, fun _ _ _ _ _ _ _ _ _ h a v => h.map_smul a v⟩
theorem proof8 : obligation8 := ⟨True.intro, fun _ _ _ _ _ _ _ _ _ h m n => h.map_add m n⟩
/-- The kernel of a linear map is Mathlib's `LinearMap.ker` of the map. -/
theorem proof9 : obligation9 := ⟨fun _ _ _ _ _ _ _ _ _ h => ⟨h, fun _ _ => h⟩,
  fun _ _ _ _ _ _ _ _ T h => ⟨LinearMap.ker (IsLinearMap.mk' T h), by ext x; simp [LinearMap.mem_ker]; exact Iff.rfl⟩⟩
theorem proof10 : obligation10 := ⟨fun _ _ _ _ _ _ _ _ _ h _ => h, fun _ _ _ _ _ _ _ _ T h =>
  ⟨fun hinj v => ⟨fun hv => hinj (hv.trans h.map_zero.symm), fun hv => by rw [hv, h.map_zero]⟩,
   fun hk x y hxy => sub_eq_zero.mp ((hk (x - y)).1 (by rw [h.map_sub, hxy, sub_self]))⟩⟩

/-! ## Subspaces, spans and bases -/

theorem proof11 : obligation11 := ⟨True.intro, fun _ _ _ _ _ _ ⟨p, hp⟩ _ u hu w hw => by
  subst hp; exact p.add_mem hu hw⟩
theorem proof12 : obligation12 := ⟨True.intro, fun _ _ _ _ _ _ ⟨p, hp⟩ a u hu _ _ => by
  subst hp; exact p.smul_mem a hu⟩
theorem proof13 : obligation13 := ⟨True.intro, fun _ _ _ _ _ _ ⟨p, hp⟩ _ ⟨q, hq⟩ => by
  subst hp hq; exact ⟨p ⊓ q, rfl⟩⟩
theorem proof14 : obligation14 := ⟨True.intro, fun K _ _ _ _ S => ⟨Submodule.span K S, rfl⟩⟩
theorem proof15 : obligation15 := ⟨True.intro, fun _ _ _ _ _ _ h => h.1⟩
theorem proof16 : obligation16 := ⟨True.intro, fun K _ _ _ _ B h v =>
  ⟨fun _ => True.intro, fun _ => by show v ∈ Submodule.span K B; rw [h.2]; exact Submodule.mem_top⟩⟩
theorem proof17 : obligation17 := ⟨True.intro, fun _ _ _ _ _ _ h h0 => h.ne_zero ⟨0, h0⟩ rfl⟩

/-! ## Dimension -/

theorem proof18 : obligation18 := ⟨True.intro, fun K _ V _ _ _ U _ => by
  show ((Module.finrank K (Submodule.span K U) : ℕ) : ℝ) ≤ ((Module.finrank K (Submodule.span K (Set.univ : Set V)) : ℕ) : ℝ)
  rw [Submodule.span_univ]
  exact_mod_cast Submodule.finrank_mono le_top⟩
theorem proof19 : obligation19 := ⟨True.intro, fun _ _ _ _ _ _ => rfl⟩

/-! ## A notion of the article -/

theorem proof20 : obligation20 := ⟨True.intro, fun F _ _ _ _ B h v =>
  ⟨fun _ => True.intro, fun _ => by show v ∈ Submodule.span F B; rw [h.2]; exact Submodule.mem_top⟩⟩

/-! ## Algebras -/

theorem proof21 : obligation21 := ⟨True.intro, fun _ _ _ _ _ c a b => (smul_mul_assoc c a b).symm⟩
theorem proof22 : obligation22 := ⟨True.intro, fun _ _ _ _ _ c a b => smul_add c a b⟩
theorem proof23 : obligation23 := ⟨True.intro, fun _ _ _ _ _ _ _ _ _ ⟨φ, hφ⟩ a b => by
  subst hφ
  exact map_mul φ a b⟩
theorem proof24 : obligation24 := ⟨True.intro, fun _ _ _ _ _ _ _ _ _ ⟨φ, hφ⟩ c a => by
  subst hφ
  exact map_smul φ c a⟩
theorem proof25 : obligation25 := ⟨True.intro, fun _ _ _ _ _ _ ⟨S, hS⟩ => by
  subst hS
  exact S.one_mem⟩
theorem proof26 : obligation26 := ⟨True.intro, fun _ _ _ _ _ a b => mul_comm a b⟩
theorem proof27 : obligation27 := ⟨True.intro, fun _ _ _ _ _ _ _ _ ⟨e⟩ => ⟨e.symm⟩⟩
theorem proof28 : obligation28 := ⟨True.intro, fun _ _ _ _ _ _ ⟨S, hS⟩ => by
  subst hS
  exact ⟨Subalgebra.toSubmodule S, rfl⟩⟩

end TypeModules.Proofs
