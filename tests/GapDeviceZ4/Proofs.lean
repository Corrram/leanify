import GapDeviceZ4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceZ4.Proofs
open GapDeviceZ4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ y z hz; exact ⟨Filter.codiscreteWithin y, Set.ext fun t => (hz t).symm⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact Filter.mem_inf_of_left (Filter.mem_of_superset ‹_› Set.subset_union_left)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i hA x hx; obtain ⟨F, rfl⟩ := ‹ZIsFilterOf _›; simp only [ZFilOf_sets] at hx; exact Filter.mem_ker.mp hx _ hA⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; obtain ⟨F, rfl⟩ := ‹ZIsFilterOf _›; exact ⟨F, rfl, Asymptotics.isBigOWith_refl _ _⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; assumption⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; assumption⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; assumption⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; exact Subring.subset_closure ‹_›⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact Subsemiring.subset_closure ‹_›⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; exact Subfield.subset_closure ‹_›⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; exact Subsemigroup.subset_closure ‹_›⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; exact AddSubsemigroup.subset_closure ‹_›⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; exact NonUnitalSubring.subset_closure ‹_›⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; exact NonUnitalSubsemiring.subset_closure ‹_›⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; exact Subgroup.subset_normalClosure ‹_›⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; exact LieSubalgebra.subset_lieSpan ‹_›⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; exact AddSubmonoid.mem_multiples _⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; apply ZOneMem⟩

end GapDeviceZ4.Proofs
