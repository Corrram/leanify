import GapSortJF61.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF61.Proofs
open GapSortJF61 Leanify.Types CategoryTheory AlgebraicGeometry

/- sinksingle -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ X Y f E hE D hD S hS h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, _, CategoryTheory.CategoryStruct.id _, _, ⟨PUnit.unit⟩, CategoryTheory.Category.id_comp _⟩⟩
/- sinkpullbacks -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ X Y f E hE D hD S hS h; exact ⟨hE, fun _ => inferInstance⟩⟩
/- sinkpullback -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro C _ X Y f E hE D hD S hS hp; exact ⟨⟨hE, fun _ => inferInstance⟩, fun _ => hS⟩, by
  unfold claim2; intro C _ X Y f E hE D hD S hS hp h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; have hh : ∀ i, CategoryTheory.Limits.HasPullback (CategoryTheory.CategoryStruct.comp f (CategoryTheory.eqToHom rfl)) (E.f i) := fun _ => inferInstance; have e : JFMorFamilyPullbackOf ⟨X, E⟩ f = ⟨Y, CategoryTheory.PreZeroHypercover.pullback₁ (CategoryTheory.CategoryStruct.comp f (CategoryTheory.eqToHom rfl)) E⟩ := (dite_eq_left rfl).trans (dite_eq_left hh); delta JFMorFamilyPullbackOf at e; have e2 : JFSievePullbackOf ⟨X, E.sieve₀⟩ f = ⟨Y, E.sieve₀.pullback f⟩ := dite_eq_left rfl; delta JFSievePullbackOf at e2; rw [e, e2]; refine congrArg (Sigma.mk Y) ?_; ext Z g; have hc : ∀ i, CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.pullback.snd (CategoryTheory.CategoryStruct.comp f (CategoryTheory.eqToHom rfl)) (E.f i)) (E.f i) = CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.pullback.fst (CategoryTheory.CategoryStruct.comp f (CategoryTheory.eqToHom rfl)) (E.f i)) f := fun i => CategoryTheory.Limits.pullback.condition.symm.trans (congrArg (CategoryTheory.CategoryStruct.comp _) (CategoryTheory.Category.comp_id f)); constructor
  · rintro ⟨_, a, _, ⟨i⟩, rfl⟩; exact ⟨_, CategoryTheory.CategoryStruct.comp a (CategoryTheory.Limits.pullback.snd _ _), _, ⟨i⟩, (CategoryTheory.Category.assoc _ _ _).trans ((congrArg (CategoryTheory.CategoryStruct.comp a) (hc i)).trans (CategoryTheory.Category.assoc _ _ _).symm)⟩
  · rintro ⟨_, a, _, ⟨i⟩, h⟩; exact ⟨_, CategoryTheory.Limits.pullback.lift g a ((congrArg (CategoryTheory.CategoryStruct.comp g) (CategoryTheory.Category.comp_id f)).trans h.symm), _, ⟨i⟩, CategoryTheory.Limits.pullback.lift_fst _ _ _⟩⟩
/- sinkpushforward -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; simp_all, by
  unfold claim3; intro C _ X Y f E hE D hD T hT R hR h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; have e : JFMorFamilyPushforwardOf ⟨Y, E⟩ f = ⟨X, E.pushforward (CategoryTheory.CategoryStruct.comp (CategoryTheory.eqToHom rfl) f)⟩ := dite_eq_left rfl; delta JFMorFamilyPushforwardOf at e; have e2 : JFSievePushforwardOf ⟨Y, E.sieve₀⟩ f = ⟨X, E.sieve₀.pushforward f⟩ := dite_eq_left rfl; delta JFSievePushforwardOf at e2; rw [e, e2]; refine congrArg (Sigma.mk X) ?_; ext Z g; constructor
  · rintro ⟨_, a, _, ⟨i⟩, rfl⟩; exact ⟨CategoryTheory.CategoryStruct.comp a (E.f i), by simp [CategoryTheory.PreZeroHypercover.pushforward]; exact CategoryTheory.Category.assoc _ _ _, _, a, _, ⟨i⟩, rfl⟩
  · rintro ⟨_, rfl, _, a, _, ⟨i⟩, rfl⟩; exact ⟨_, a, _, ⟨i⟩, by simp [CategoryTheory.PreZeroHypercover.pushforward]⟩⟩
/- presievepullbacks -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ X Y f E hE D hD T hT R hR h; exact ⟨hR, inferInstance⟩⟩
/- sinkpresieve -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ X E hE D hD H hH S hS R hR h; subst h; rfl⟩
/- sinkpairwise -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ X E hE D hD H hH S hS R hR h; exact fun _ _ => inferInstance⟩
/- sinkunion -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intros; simp_all, by
  unfold claim7; intro C _ X E hE D hD H hH S hS R hR h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, D⟩ := D; replace hD := hD.symm; subst hD; have e : JFMorFamilySumOf ⟨X, E⟩ ⟨X, D⟩ = ⟨X, E.sum D⟩ := dite_eq_left rfl; delta JFMorFamilySumOf at e; rw [e]; refine ⟨rfl, ?_⟩; rintro Z g ⟨_, a, _, ⟨i⟩, rfl⟩; exact ⟨_, a, _, ⟨Sum.inl i⟩, rfl⟩⟩
/- sinkrefinement -/
theorem proof8 : obligation8 := ⟨by unfold meaningful8; intro C _ X E hE D hD H hH S hS R hR hp; exact ⟨hE.trans hD.symm, fun _ _ => inferInstance⟩, by
  unfold claim8; intro C _ X E hE D hD H hH S hS R hR hp h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, D⟩ := D; replace hD := hD.symm; subst hD; have hh : JFRefinementDomOf ⟨X, E⟩ ⟨X, D⟩ := ⟨rfl, fun _ _ => inferInstance⟩; have e : JFMorFamilyInterOf ⟨X, E⟩ ⟨X, D⟩ = _ := dite_eq_left hh; delta JFMorFamilyInterOf at e; rw [e]; have hi : ∀ i j, CategoryTheory.Limits.HasPullback (E.f i) (D.f j) := fun _ _ => inferInstance; exact ⟨rfl, (CategoryTheory.PreZeroHypercover.interFst E D).sieve₀_le_sieve₀⟩⟩
/- sinkimage -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro C _ D _ F X E hE S hS h; subst h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; exact congrArg (Sigma.mk _) (CategoryTheory.PreZeroHypercover.sieve₀_map _)⟩
/- sinkcovering -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro C _ X K E hE h; exact CategoryTheory.Precoverage.Saturate.of _ _ h⟩

end GapSortJF61.Proofs
