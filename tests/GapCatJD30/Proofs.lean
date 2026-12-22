import GapCatJD30.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD30.Proofs
open GapCatJD30 Leanify.Types CategoryTheory

theorem sub_eq {C : Type} [Leanify.Types.SmallGroupoid C] {S : ArrowsOf C → Prop} {T : Subgroupoid C} (h : JDIsSubgroupoidAs S T) : JDSub S = T := by
  have hex : ∃ T, JDIsSubgroupoidAs S T := ⟨T, h⟩
  unfold JDSub
  rw [dite_eq_left hex]
  have h' := hex.choose_spec
  ext X Y f
  exact (h' X Y f).symm.trans (h X Y f)
theorem class_as {C : Type} [Leanify.Types.SmallGroupoid C] (T : Subgroupoid C) : JDIsSubgroupoidAs (JDClassOf T) T := fun _ _ _ => Iff.rfl
/- kernormal -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ D _ F T _
  exact ⟨fun _ _ => ⟨trivial, trivial⟩, Subgroupoid.ker F, class_as _, Subgroupoid.ker_isNormal F⟩⟩
/- comapnormal -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro C _ D _ F T _ ⟨_, T', h, _⟩; exact ⟨T', h⟩, by
  unfold claim1
  intro C _ D _ F T _ ⟨_, T', h, hn⟩
  rw [sub_eq h]
  exact ⟨fun _ _ => ⟨trivial, trivial⟩, Subgroupoid.comap F T', class_as _, Subgroupoid.isNormal_comap F hn⟩⟩
/- kerobj -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ D _ F T _ X Y f h
  exact ((Subgroupoid.mem_ker_iff F f).1 h).1⟩
/- comapmem -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro C _ D _ F T ⟨_, h⟩ X Y f; exact h, by
  unfold claim3
  intro C _ D _ F T ⟨_, T', h⟩ X Y f
  rw [sub_eq h]
  exact h _ _ _⟩
/- mapmem -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro C _ D _ F hF S ⟨_, h⟩ X Y f _; exact ⟨h, hF⟩, by
  unfold claim4
  intro C _ D _ F hF S ⟨_, S', h⟩ X Y f hf
  rw [dite_eq_left hF, sub_eq h]
  exact Subgroupoid.Map.Arrows.im f ((h _ _ _).1 hf)⟩
/- immem -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; assumption, by
  unfold claim5
  intro C _ D _ F hF S _ X Y f
  rw [dite_eq_left hF]
  exact Subgroupoid.Map.Arrows.im f trivial⟩
/- gennormal -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C _ S _ W
  exact ⟨fun _ _ => ⟨trivial, trivial⟩, _, class_as _, Subgroupoid.generatedNormal_isNormal _⟩⟩
/- discnormal -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro C _ S _
  exact ⟨fun _ _ => ⟨trivial, trivial⟩, _, class_as _, Subgroupoid.discrete_isNormal⟩⟩
/- isodisc -/
theorem proof8 : obligation8 := ⟨by unfold meaningful8; intro C _ S ⟨_, h⟩; exact h, by
  unfold claim8
  intro C _ S _
  exact ⟨_, class_as _, Subgroupoid.disconnect_isTotallyDisconnected _⟩⟩
/- genmem -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro C _ S _ W X Y f g h
  exact Subgroupoid.subset_generated _ X Y h⟩
/- gensub -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro C _ S ⟨_, T, hT⟩ W X Y f g ⟨h, hf⟩
  exact (hT _ _ _).2 (Set.mem_iInter₂.1 hf T (fun c d p hp => (hT _ _ _).1 (h _ hp)))⟩
/- discmem -/
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11
  intro C _ S _ W X Y f g h
  exact ((Subgroupoid.mem_discrete_iff f).1 h).1⟩
/- totdisc -/
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12
  intro C _ S _ W X Y f g ⟨⟨T, hT, hd⟩, hf⟩
  exact (Subgroupoid.isTotallyDisconnected_iff T).1 hd X Y ⟨f, (hT _ _ _).1 hf⟩⟩
/- subthin -/
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13
  intro C _ S _ W X Y f g ⟨⟨T, hT, ht⟩, hf, hg⟩
  have hf := (hT _ _ _).1 hf
  have hg := (hT _ _ _).1 hg
  have q := (ht ⟨X, Subgroupoid.mem_objs_of_src T hf⟩ ⟨Y, Subgroupoid.mem_objs_of_tgt T hf⟩).elim ⟨f, hf⟩ ⟨g, hg⟩
  exact congrArg Subtype.val q⟩

end GapCatJD30.Proofs
