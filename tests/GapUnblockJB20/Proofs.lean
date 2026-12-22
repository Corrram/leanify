import GapUnblockJB20.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB20.Proofs
open GapUnblockJB20 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro x hx _; obtain ⟨k, hk⟩ := hx; exact ⟨k, hk.symm⟩, by
  unfold claim0; intro n _ S; exact inferInstanceAs (Finite (S.toLightDiagram.diagram.obj ⟨⌊n⌋₊⟩ : FintypeCat))⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro x hx _; obtain ⟨k, hk⟩ := hx; exact ⟨k, hk.symm⟩, by
  unfold claim1; exact fun n _ S => LightProfinite.proj_surjective S _⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro x hx y hy _; obtain ⟨k, hk⟩ := hx; obtain ⟨⟨l, hl⟩, h⟩ := hy; exact ⟨⟨k, hk.symm⟩, ⟨l, hl.symm⟩, h⟩, by
  unfold claim2; intro m _ n hn S
  have h : ⌊n⌋₊ ≤ ⌊m⌋₊ := Nat.floor_mono hn.2
  rw [dite_eq_left h]; exact LightProfinite.surjective_transitionMapLE S h⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro S rfl h; exact (inferInstance : Infinite (Option ℕ)).not_finite h⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro J _ F u v a h; have := h; exact CategoryTheory.Functor.map_isIso F a⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro J _ F u v a h; have := h; exact CategoryTheory.Functor.map_isIso F a⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro J _ F u v a h; have := h; exact CategoryTheory.Functor.map_isIso F a⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro J _ F u v a h; have := h; exact CategoryTheory.Functor.map_isIso F a⟩
open CategoryTheory Limits in
/-- The projection of a limit to the value at an initial object is an isomorphism. -/
theorem cone_iso {J C : Type*} [Category J] [Category C] {F : J ⥤ C} {c : Cone F} (hc : IsLimit c) {j : J} (hj : IsInitial j) :
    IsIso (c.π.app j) :=
  ⟨hc.lift (coneOfDiagramInitial hj F), hc.hom_ext fun i => by
    rw [Category.assoc, hc.fac]; simp [coneOfDiagramInitial], by rw [hc.fac]; simp [coneOfDiagramInitial]⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro J _ F j ⟨h⟩; exact cone_iso (Profinite.limitConeIsLimit F) h⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro J _ F j ⟨h⟩; exact cone_iso (CompHaus.limitConeIsLimit F) h⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; rintro J _ F j ⟨h⟩; exact cone_iso (ProfiniteGrp.limitConeIsLimit F) h⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; rintro J _ F j ⟨h⟩; exact cone_iso (ProfiniteAddGrp.limitConeIsLimit F) h⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; exact fun P => ProfiniteGrp.isIso_toLimit P⟩
open CategoryTheory in
/-- The image of a profinite group is dense in the limit of its finite quotients (the additive form of
`ProfiniteGrp.denseRange_toLimit`). -/
theorem dense_toLimit (P : ProfiniteAddGrp.{0}) : DenseRange (ProfiniteAddGrp.toLimit P) := by
  apply dense_iff_inter_open.mpr
  rintro U ⟨s, hsO, hsv⟩ ⟨⟨spc, hspc⟩, uDefaultSpec⟩
  simp_rw [← hsv, Set.mem_preimage] at uDefaultSpec
  rcases (isOpen_pi_iff.mp hsO) _ uDefaultSpec with ⟨J, fJ, hJ1, hJ2⟩
  let M := iInf (fun (j : J) => j.1.1.1)
  have hM : M.Normal := AddSubgroup.normal_iInf_normal fun j => j.1.isNormal'
  have hMOpen : IsOpen (M : Set P) := by
    rw [AddSubgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => i.1.1.isOpen'
  let m : OpenNormalAddSubgroup P := { M with isOpen' := hMOpen }
  rcases QuotientAddGroup.mk'_surjective M (spc m) with ⟨origin, horigin⟩
  use (ProfiniteAddGrp.toLimit P) origin
  refine ⟨?_, origin, rfl⟩
  rw [← hsv]
  apply hJ2
  intro a a_in_J
  let M_to_Na : m ⟶ a := (iInf_le (fun (j : J) => j.1.1.1) ⟨a, a_in_J⟩).hom
  rw [← (P.toLimit origin).property M_to_Na]
  change (P.toFiniteQuotientFunctor.map M_to_Na) (QuotientAddGroup.mk' M origin) ∈ _
  rw [horigin]
  exact Set.mem_of_eq_of_mem (hspc M_to_Na) (hJ1 a a_in_J).2
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro P
  have hs : Function.Surjective (ProfiniteAddGrp.toLimit P) := by
    have hc : IsClosed (Set.range P.toLimit) := P.toLimit.hom.continuous_toFun.isClosedMap.isClosed_range
    rw [← Set.range_eq_univ, ← closure_eq_iff_isClosed.mpr hc, Dense.closure_eq (dense_toLimit P)]
  have : CategoryTheory.IsIso ((CategoryTheory.forget ProfiniteAddGrp.{0}).map (ProfiniteAddGrp.toLimit P)) :=
    (CategoryTheory.isIso_iff_bijective _).2 ⟨ProfiniteAddGrp.toLimit_injective P, hs⟩
  exact CategoryTheory.isIso_of_reflects_iso _ (CategoryTheory.forget ProfiniteAddGrp.{0})⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro G H f h
  have : CategoryTheory.IsIso ((CategoryTheory.forget ProfiniteGrp.{0}).map f) := (CategoryTheory.isIso_iff_bijective _).2 h
  exact CategoryTheory.isIso_of_reflects_iso f (CategoryTheory.forget ProfiniteGrp.{0})⟩
theorem proof15 : obligation15 := ⟨by
  unfold meaningful15; rintro G _ _ _ _ _ _ H _ _ _ _ _ _ z ⟨⟨φ, rfl⟩, hz⟩ _; exact ⟨⟨φ, hz⟩, rfl⟩, by
  unfold claim15; rintro G _ _ _ _ _ _ H _ _ _ _ _ _ z ⟨⟨φ, rfl⟩, hz⟩ hb
  have h : ∃ g : G →ₜ* H, (⇑g : G → H) = (φ : G → H) := ⟨⟨φ, hz⟩, rfl⟩
  rw [dite_eq_left h]
  have hc := Classical.choose_spec h
  have hb' : Function.Bijective ((CategoryTheory.forget ProfiniteGrp.{0}).map (ProfiniteGrp.ofHom (Classical.choose h))) := by
    change Function.Bijective (⇑(Classical.choose h) : G → H); rw [hc]; exact hb
  have := (CategoryTheory.isIso_iff_bijective _).2 hb'
  exact CategoryTheory.isIso_of_reflects_iso _ (CategoryTheory.forget ProfiniteGrp.{0})⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro G H f h; exact CategoryTheory.Functor.mono_of_mono_map (CategoryTheory.forget₂ ProfiniteGrp.{0} GrpCat.{0}) h⟩

end GapUnblockJB20.Proofs
