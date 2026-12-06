import TypeQuotients.Article
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

/-! # Proofs of the claims of `article.tex`

Quotients of a group by a normal subgroup and of a ring by an ideal, the separation axioms by their letters, and the closure as a bar.
The proofs use Mathlib's lemmas about the structures that the statements name.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace TypeQuotients.Proofs
open TypeQuotients Leanify.Types

/-! Quotients: the statements are about Mathlib's `G ⧸ N` and `R ⧸ I`. -/

theorem proof0 : obligation0 := ⟨True.intro, fun G _ N _ => by
  constructor
  · intro h a b
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    exact h _ _
  · intro h x y
    induction x using QuotientGroup.induction_on with | _ a => ?_
    induction y using QuotientGroup.induction_on with | _ b => ?_
    have e := h a b
    rw [← QuotientGroup.eq_one_iff] at e
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at e
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at e⟩

theorem proof1 : obligation1 := ⟨True.intro, fun _ _ I =>
  (Ideal.Quotient.isDomain_iff_prime I).trans
    ⟨fun h => isPrimeIdealOf_univ.mpr ⟨I, h, rfl⟩, fun h => by
      obtain ⟨J, hJ, e⟩ := isPrimeIdealOf_univ.mp h
      exact SetLike.coe_injective e ▸ hJ⟩⟩

theorem proof2 : obligation2 := ⟨fun _ _ _ N _ => ⟨⟨⊤, Subgroup.coe_top⟩, ⟨N, rfl⟩⟩, fun G _ _ N _ => by
  simp only [cardOf, indexIn, Subgroup.closure_eq, Subgroup.closure_univ, Subgroup.relIndex_top_right,
    Set.ncard_univ]
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, fun _ _ _ _ a b => mul_comm a b⟩

theorem proof4 : obligation4 := ⟨True.intro, fun _ _ _ _ H => H.one_mem⟩

theorem proof5 : obligation5 := ⟨True.intro, fun _ _ N _ _ =>
  isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)⟩

theorem proof6 : obligation6 := ⟨True.intro, fun _ _ I =>
  ⟨fun h => isMaximalIdealOf_univ.mpr
      ⟨I, Ideal.Quotient.maximal_of_isField I h.isField, rfl⟩, fun h => by
    obtain ⟨J, hJ, e⟩ := isMaximalIdealOf_univ.mp h
    obtain rfl := SetLike.coe_injective e
    exact ⟨(Ideal.Quotient.maximal_ideal_iff_isField_quotient J).mp hJ⟩⟩⟩

theorem proof7 : obligation7 := ⟨True.intro, fun _ _ h => h.isField.isDomain⟩

theorem proof8 : obligation8 := ⟨True.intro, fun _ _ _ _ => isClosed_singleton⟩

theorem proof9 : obligation9 := ⟨True.intro, fun _ _ _ => inferInstance⟩

theorem proof10 : obligation10 := ⟨True.intro, fun _ _ _ => subset_closure rfl⟩

end TypeQuotients.Proofs
