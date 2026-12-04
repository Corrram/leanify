import GapTypes.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTypes.Proofs
open GapTypes Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by unfold claim0; intros; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by unfold claim1; intros; infer_instance⟩
theorem proof2 : obligation2 := ⟨True.intro, fun _ _ h => h⟩
theorem proof3 : obligation3 := ⟨True.intro, by unfold claim3; intros; infer_instance⟩
theorem proof4 : obligation4 := ⟨True.intro, by unfold claim4; intros; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by unfold claim5; intros; infer_instance⟩
theorem proof6 : obligation6 := ⟨True.intro, by unfold claim6; intros; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by unfold claim7; intros; infer_instance⟩
theorem proof8 : obligation8 := ⟨True.intro, fun _ _ h => h⟩
theorem proof9 : obligation9 := ⟨True.intro, fun _ _ a => add_zero a⟩
theorem proof10 : obligation10 := ⟨True.intro, fun _ _ a b => mul_comm a b⟩
theorem proof11 : obligation11 := ⟨True.intro, fun _ _ a => mul_one a⟩
theorem proof12 : obligation12 := ⟨True.intro, fun _ _ a b => mul_comm a b⟩
theorem proof13 : obligation13 := ⟨True.intro, by unfold claim13; intros; infer_instance⟩
theorem proof14 : obligation14 := ⟨True.intro, fun _ _ _ => isClosed_closure⟩
theorem proof15 : obligation15 := ⟨True.intro, fun _ _ z => OrderTop.bddAbove z⟩
theorem proof16 : obligation16 := ⟨True.intro, fun _ _ a => le_refl a⟩
theorem proof17 : obligation17 := ⟨True.intro, fun _ _ a => le_refl a⟩
theorem proof18 : obligation18 := ⟨True.intro, fun _ _ _ => (gcd_eq_zero_iff 0 0).2 ⟨rfl, rfl⟩⟩
theorem proof19 : obligation19 := ⟨True.intro, fun _ _ _ a => lcm_zero_right a⟩
theorem proof20 : obligation20 := ⟨True.intro, fun _ _ _ h => h.nonempty⟩
theorem proof21 : obligation21 := ⟨True.intro, fun _ _ _ h => h.isGδ⟩
theorem proof22 : obligation22 := ⟨True.intro, fun _ _ _ _ h => h.1.mono h.2⟩
theorem proof23 : obligation23 := ⟨True.intro, fun _ _ _ h => h.nonempty⟩
theorem proof24 : obligation24 := ⟨True.intro, fun _ _ _ z => isTotallyDisconnected_of_totallyDisconnectedSpace z⟩
theorem proof25 : obligation25 := ⟨True.intro, fun _ _ _ => isClosed_connectedComponent⟩
theorem proof26 : obligation26 := ⟨True.intro, fun _ _ _ _ _ _ _ _ h => h.isStarNormal⟩
theorem proof27 : obligation27 := ⟨True.intro, fun _ _ _ _ _ _ _ _ h => IsSelfAdjoint.star_iff.2 h⟩
theorem proof28 : obligation28 := ⟨True.intro, fun _ _ _ _ _ h => h.isOpenMap⟩
theorem proof29 : obligation29 := ⟨True.intro, fun _ _ _ _ _ h => h.isClosedMap⟩
theorem proof30 : obligation30 := ⟨True.intro, fun _ _ _ _ _ h => h.surjective⟩
theorem proof31 : obligation31 := ⟨True.intro, fun _ _ _ _ _ h => h.continuous⟩
theorem proof32 : obligation32 := ⟨True.intro, fun _ _ _ _ _ h => h.isClosedMap⟩
theorem proof33 : obligation33 := ⟨True.intro, fun _ _ _ _ _ _ h => h.isClosedMap⟩
theorem proof34 : obligation34 := ⟨True.intro, fun _ _ _ _ _ h => h.continuous⟩
theorem proof35 : obligation35 := ⟨True.intro, fun _ _ _ _ _ h => h.isOpenMap⟩

theorem proof36 : obligation36 := ⟨True.intro, by unfold claim36; intros; assumption⟩
theorem proof37 : obligation37 := ⟨True.intro, by unfold claim37; intros; assumption⟩
theorem proof38 : obligation38 := ⟨True.intro, by unfold claim38; intros; assumption⟩
theorem proof39 : obligation39 := ⟨True.intro, by unfold claim39; trivial⟩
theorem proof40 : obligation40 := ⟨True.intro, by unfold claim40; intros; exact (by assumption : IsOpen _).measurableSet⟩
theorem proof41 : obligation41 := ⟨True.intro, by unfold claim41; trivial⟩
theorem proof42 : obligation42 := ⟨True.intro, by unfold claim42; intros; assumption⟩

theorem proof43 : obligation43 := ⟨True.intro, fun _ _ _ _ _ h => h.continuous⟩
theorem proof44 : obligation44 := ⟨True.intro, fun _ _ _ _ _ h => h.measurable⟩
theorem proof45 : obligation45 := ⟨True.intro, fun _ _ _ h => h⟩
theorem proof46 : obligation46 := ⟨True.intro, fun _ _ _ h _ ha _ hab => h hab ha⟩
theorem proof47 : obligation47 := ⟨True.intro, fun _ _ _ h _ ha _ hab => h hab ha⟩
theorem proof48 : obligation48 := ⟨True.intro, fun _ _ _ h _ ha _ hb => h _ ha _ hb⟩
theorem proof49 : obligation49 := ⟨True.intro, fun _ _ _ _ _ ht _ ⟨ha, e⟩ h => h ht ha e⟩
theorem proof50 : obligation50 := ⟨True.intro, fun _ _ _ _ _ _ hb h => h hb⟩
theorem proof51 : obligation51 := ⟨True.intro, fun _ _ _ _ _ h => h.injOn⟩
theorem proof52 : obligation52 := ⟨True.intro, by unfold claim52; intro X _ _ a b h; exact eq_zero_or_eq_zero_of_mul_eq_zero h⟩
theorem proof53 : obligation53 := ⟨True.intro, by unfold claim53; intro X _ _ a; exact exists_gt a⟩
theorem proof54 : obligation54 := ⟨True.intro, by unfold claim54; intro X _ _ a; exact exists_lt a⟩
theorem proof55 : obligation55 := ⟨True.intro, by unfold claim55; intro X _ _ _ a; exact isClosed_Iic⟩
theorem proof56 : obligation56 := ⟨True.intro, by unfold claim56; intro X _ _ a b; exact directed_of (· ≤ ·) a b⟩
theorem proof57 : obligation57 := ⟨True.intro, fun _ _ _ _ _ h => h⟩
theorem proof58 : obligation58 := ⟨True.intro, by unfold claim58; intro X _ _ a; exact Order.le_succ a⟩
theorem proof59 : obligation59 := ⟨True.intro, by unfold claim59; intro X _ _ a b h; exact Order.succ_le_succ h⟩
theorem proof60 : obligation60 := ⟨True.intro, by unfold claim60; intro X _ _ a; exact Order.pred_le a⟩
theorem proof61 : obligation61 := ⟨True.intro, by unfold claim61; intro G _ A h a ha b hb c hc; exact h ha hb hc.1 hc.2⟩
theorem proof62 : obligation62 := ⟨True.intro, by
  unfold claim62; intro R _ I x hx
  show x ∈ ((Ideal.span (I : Set R)).radical : Set R)
  rw [Ideal.span_eq]; exact Ideal.le_radical hx⟩
theorem proof63 : obligation63 := ⟨True.intro, by
  unfold claim63; intro R _ I
  exact Leanify.Types.isIdealOf_univ.mpr ⟨I.radical, by simp [Leanify.Types.radicalOf]⟩⟩
theorem proof64 : obligation64 := ⟨True.intro, by
  unfold claim64; intro R _ I x hx
  show x ∈ ((Ideal.span (I : Set R)).jacobson : Set R)
  rw [Ideal.span_eq]; exact Ideal.le_jacobson hx⟩
theorem proof65 : obligation65 := ⟨True.intro, by
  unfold claim65; intro R _ I J x hx
  show x ∈ ((Ideal.span (I : Set R) ⊔ Ideal.span (J : Set R) : Ideal R) : Set R)
  rw [Ideal.span_eq, Ideal.span_eq]; exact Ideal.mem_sup_left hx⟩
theorem proof66 : obligation66 := ⟨True.intro, by
  unfold claim66; intro R _ I J x hx y hy
  show x * y ∈ ((Ideal.span (I : Set R) * Ideal.span (J : Set R) : Ideal R) : Set R)
  rw [Ideal.span_eq, Ideal.span_eq]; exact Ideal.mul_mem_mul hx hy⟩
theorem proof67 : obligation67 := ⟨True.intro, by
  unfold claim67; intro E _ _ S x y hy hx
  exact (Submodule.mem_orthogonal _ _).1 hx y (Submodule.subset_span hy)⟩
theorem proof68 : obligation68 := ⟨True.intro, by unfold claim68; intro M _ a; exact add_zero a⟩
theorem proof69 : obligation69 := ⟨True.intro, by unfold claim69; intro G _ a; exact add_neg_cancel a⟩
theorem proof70 : obligation70 := ⟨True.intro, by unfold claim70; intro M _ a b; exact add_comm a b⟩
theorem proof71 : obligation71 := ⟨True.intro, by unfold claim71; intro X _ a b h; exact Set.left_mem_Icc.2 h⟩
theorem proof72 : obligation72 := ⟨True.intro, by unfold claim72; intro X _ a b c h; exact h.1⟩
theorem proof73 : obligation73 := ⟨True.intro, fun _ _ h _ ha _ hb => h ha hb⟩
theorem proof74 : obligation74 := ⟨True.intro, by unfold claim74; intro R _ a b h; exact h.symm⟩
theorem proof75 : obligation75 := ⟨True.intro, by
  unfold claim75; intro X A B x ⟨hA, hB⟩
  exact Or.inl ⟨hA, hB⟩⟩
theorem proof76 : obligation76 := ⟨True.intro, by
  unfold claim76; intro R _ _ _ a b h c hc; exact mul_le_mul_of_nonneg_right h hc⟩
theorem proof77 : obligation77 := ⟨True.intro, by
  unfold claim77; intro M _ _ _ a b h c; exact add_le_add_left h c⟩
theorem proof78 : obligation78 := ⟨True.intro, by unfold claim78; intro R _ _ _ a; exact add_zero a⟩
theorem proof79 : obligation79 := ⟨True.intro, by unfold claim79; intro M _ _ _ a; exact add_zero a⟩
theorem proof80 : obligation80 := ⟨True.intro, by unfold claim80; intro X _ _; infer_instance⟩
theorem proof81 : obligation81 := ⟨True.intro, by
  unfold claim81; intro X A B h; funext s
  have h' : IsCompl A B := h
  apply propext; constructor
  · rintro ⟨ha, hb⟩
    have h2 : (A ⊓ B) s := ⟨ha, hb⟩
    rw [h'.inf_eq_bot] at h2
    exact fun _ => h2 |> fun h3 => h3.elim
  · intro hf; exact absurd True.intro hf⟩

theorem proof82 : obligation82 := ⟨True.intro, by
  unfold claim82; intro M _ _ _ a b h c; exact mul_le_mul_left h c⟩
theorem proof83 : obligation83 := ⟨True.intro, by
  unfold claim83; intro M _ _ _ a b c h; exact le_of_add_le_add_right h⟩
theorem proof84 : obligation84 := ⟨True.intro, by
  unfold claim84; intro G _ _ _ a h; exact neg_nonpos.mpr h⟩

theorem proof85 : obligation85 := ⟨True.intro, by unfold claim85; intro G _ _ _ a; exact add_zero a⟩
theorem proof86 : obligation86 := ⟨True.intro, by unfold claim86; intro G _ _ _ a; exact mul_one a⟩
theorem proof87 : obligation87 := ⟨True.intro, by unfold claim87; intro X _ _ _; infer_instance⟩

theorem proof88 : obligation88 := ⟨True.intro, by
  unfold claim88; intro E _ _ A _ x hx; exact hx.1⟩
theorem proof89 : obligation89 := ⟨True.intro, by
  unfold claim89; intro E _ _ A; exact convex_convexHull ℝ A⟩

theorem proof90 : obligation90 := ⟨True.intro, by unfold claim90; intro X _ A; exact isClosed_frontier⟩
theorem proof91 : obligation91 := ⟨True.intro, by unfold claim91; intro X _ A; exact Metric.diam_nonneg⟩
theorem proof92 : obligation92 := ⟨True.intro, by
  unfold claim92; intro G _ g; exact ⟨Subgroup.centralizer {g}, rfl⟩⟩

theorem proof93 : obligation93 := ⟨True.intro, by
  unfold claim93; intro R _ a
  refine ⟨⟨(Ideal.span {a}).toAddSubgroup, rfl⟩, fun _ _ => trivial, fun s _ x hx => ?_⟩
  exact ⟨(Ideal.span {a}).mul_mem_left s hx, (Ideal.span {a}).mul_mem_right s hx⟩⟩
theorem proof94 : obligation94 := ⟨True.intro, by
  unfold claim94; intro X _ A hA; exact isClosed_compl_iff.mpr hA⟩
theorem proof95 : obligation95 := ⟨True.intro, by
  unfold claim95; intro G _ H
  exact ⟨Subgroup.normalizer H, by ext g; exact Subgroup.mem_normalizer_iff⟩⟩
theorem proof96 : obligation96 := ⟨True.intro, by
  unfold claim96; intro G _ g; exact ⟨g, IsConj.refl g⟩⟩
theorem proof97 : obligation97 := ⟨True.intro, by
  unfold claim97; intro G _ g; exact ⟨Subgroup.zpowers g, rfl⟩⟩

theorem proof98 : obligation98 := ⟨True.intro, by
  unfold claim98; intro X A; funext z
  exact propext ⟨fun h => absurd h.1 h.2, fun h => absurd True.intro h⟩⟩
theorem proof99 : obligation99 := ⟨True.intro, by
  unfold claim99; intro X A z
  exact ⟨fun _ => trivial, fun _ => by by_cases h : A z; exacts [Or.inl h, Or.inr h]⟩⟩

theorem proof100 : obligation100 := ⟨True.intro, by
  unfold claim100; intro X _ x r hr; exact Metric.mem_ball_self hr⟩
theorem proof101 : obligation101 := ⟨True.intro, by
  unfold claim101; intro X _ x; exact Metric.isOpen_ball⟩
theorem proof102 : obligation102 := ⟨True.intro, by
  unfold claim102; intro X _ A h; exact TotallyBounded.isBounded h⟩

theorem proof103 : obligation103 := ⟨True.intro, by
  unfold claim103; intro G _ _ _ U hU; exact hU.inv⟩
theorem proof104 : obligation104 := ⟨True.intro, by
  unfold claim104; intro X _ A hA hX; have := hX; exact hA.isComplete⟩

theorem proof105 : obligation105 := ⟨True.intro, by
  unfold claim105; intro G _ X _ x; exact MulAction.mem_orbit_self x⟩
theorem proof106 : obligation106 := ⟨True.intro, by
  unfold claim106; intro G _ X _ g x; exact MulAction.mem_orbit x g⟩
theorem proof107 : obligation107 := ⟨True.intro, by
  unfold claim107; intro G _ X _ x; exact (MulAction.stabilizer G x).one_mem⟩

theorem proof108 : obligation108 := ⟨True.intro, by
  unfold claim108; intro K _ V _ _ A _ p q v hv
  subst hv; exact vsub_vadd p q⟩
theorem proof109 : obligation109 := ⟨True.intro, by
  unfold claim109; intro K _ V _ _ A _ p v w; exact add_vadd v w p⟩

-- (polynomials over a ring of the article)
theorem proof110 : obligation110 := ⟨True.intro, by
  unfold claim110; intro R _ f g h; exact h.leadingCoeff⟩
theorem proof111 : obligation111 := ⟨True.intro, by
  unfold claim111; intro R _ f g a; exact Polynomial.eval_add⟩
theorem proof112 : obligation112 := ⟨True.intro, by
  unfold claim112; intro R _ f g a; exact Polynomial.eval_mul⟩
theorem proof113 : obligation113 := ⟨True.intro, by
  unfold claim113; intro R _ f g h; exact h.1.mul h.2⟩
theorem proof114 : obligation114 := ⟨True.intro, by
  unfold claim114; intro R _ f g; exact_mod_cast Polynomial.natDegree_comp_le⟩
theorem proof115 : obligation115 := ⟨True.intro, by
  unfold claim115; intro R _ f g; exact_mod_cast Polynomial.natTrailingDegree_le_natDegree f⟩
theorem proof116 : obligation116 := ⟨True.intro, by
  unfold claim116; intro R _ f g h; exact_mod_cast Polynomial.natDegree_modByMonic_le f h⟩
theorem proof117 : obligation117 := ⟨True.intro, by
  unfold claim117; intro R _ f g h
  have := Polynomial.natDegree_divByMonic f h
  exact_mod_cast this ▸ Nat.sub_le _ _⟩
theorem proof118 : obligation118 := ⟨True.intro, by
  unfold claim118; intro R _ f g; exact_mod_cast Polynomial.reverse_natDegree_le f⟩
theorem proof119 : obligation119 := ⟨True.intro, by
  unfold claim119; intro R _ f g; exact_mod_cast Polynomial.mirror_natDegree f⟩
theorem proof120 : obligation120 := ⟨True.intro, by
  unfold claim120; intro R _ f g h; exact h.monic⟩
theorem proof121 : obligation121 := ⟨True.intro, by
  unfold claim121; intro R _ f g h; exact h.isPrimitive⟩
theorem proof122 : obligation122 := ⟨True.intro, by
  unfold claim122; intro R _ f g
  exact_mod_cast (Polynomial.natDegree_derivative_le f).trans (Nat.sub_le _ _)⟩
theorem proof123 : obligation123 := ⟨True.intro, by
  unfold claim123; intro n _ R _ f g; exact Polynomial.coeff_add f g _⟩
theorem proof124 : obligation124 := ⟨True.intro, by
  unfold claim124; intro R _ f g a; exact Iff.rfl⟩
theorem proof125 : obligation125 := ⟨True.intro, by
  unfold claim125; intro K _ f h; exact h.squarefree⟩
theorem proof126 : obligation126 := ⟨True.intro, by
  unfold claim126; intro K _ f h
  have h1 : f.natDegree = 1 := by exact_mod_cast h
  exact Polynomial.Splits.of_degree_eq_one ((Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos).mpr h1)⟩
theorem proof127 : obligation127 := ⟨True.intro, by
  unfold claim127; intro K _ f; exact_mod_cast Polynomial.natSepDegree_le_natDegree f⟩
theorem proof128 : obligation128 := ⟨True.intro, by
  unfold claim128; intro K _ f h; exact_mod_cast h.natDegree_pos⟩
theorem proof129 : obligation129 := ⟨True.intro, by
  unfold claim129; intro R _ n _; exact Polynomial.cyclotomic.monic _ R⟩
theorem proof130 : obligation130 := ⟨True.intro, by
  unfold claim130; intro R _ _ n _; exact monic_ascPochhammer R _⟩
theorem proof131 : obligation131 := ⟨True.intro, by
  unfold claim131; intro R _ _ n _; exact monic_descPochhammer R _⟩
theorem proof132 : obligation132 := ⟨True.intro, by
  unfold claim132; intro K _ L _ _ a
  by_cases hx : IsIntegral K a
  · exact Or.inr (minpoly.monic hx)
  · left; simp [minpoly.eq_zero hx]⟩

-- (simple graphs on a type of the article)
theorem proof133 : obligation133 := ⟨True.intro, by
  unfold claim133; intro V G v w h; exact h.symm⟩
theorem proof134 : obligation134 := ⟨True.intro, by
  unfold claim134; intro V G v; exact G.irrefl⟩
theorem proof135 : obligation135 := ⟨True.intro, by
  unfold claim135; intro V G A hA B hB; exact hA.subset hB⟩
theorem proof136 : obligation136 := ⟨True.intro, by
  unfold claim136; intro V G A hA B hB; exact Set.Pairwise.mono hB hA⟩
theorem proof137 : obligation137 := ⟨True.intro, by
  unfold claim137; intro V G; exact SimpleGraph.isVertexCover_univ⟩
theorem proof138 : obligation138 := ⟨True.intro, by
  unfold claim138; intro V G h; exact h.preconnected⟩
theorem proof139 : obligation139 := ⟨True.intro, by
  unfold claim139; intro V; exact SimpleGraph.IsCompleteMultipartite.top⟩
theorem proof140 : obligation140 := ⟨True.intro, by
  unfold claim140; intro V; exact SimpleGraph.preconnected_top⟩
theorem proof141 : obligation141 := ⟨True.intro, by
  unfold claim141; intro V v; exact SimpleGraph.connected_starGraph v⟩
theorem proof142 : obligation142 := ⟨True.intro, by
  unfold claim142; intro V G u v w h; exact h.1⟩
theorem proof143 : obligation143 := ⟨True.intro, by
  unfold claim143; intro V G u v h; exact h⟩
theorem proof144 : obligation144 := ⟨True.intro, by
  unfold claim144; intro V G v hv w; exact hv w⟩
theorem proof145 : obligation145 := ⟨True.intro, by
  unfold claim145; intro V G v hv w hw; exact hv (Ne.symm hw)⟩
theorem proof146 : obligation146 := ⟨True.intro, by
  unfold claim146; intro V G A B h; exact h.symm⟩
theorem proof147 : obligation147 := ⟨True.intro, by
  unfold claim147; intro V G; exact SimpleGraph.IsContained.refl G⟩
theorem proof148 : obligation148 := ⟨True.intro, by
  unfold claim148; intro V G H h; exact h⟩

-- (square matrices over a ring of the article, indexed by a finite type of it, and n×n)
theorem proof149 : obligation149 := ⟨True.intro, by
  unfold claim149; intro R _ I _ _ A B; exact Matrix.det_mul A B⟩
theorem proof150 : obligation150 := ⟨True.intro, by
  unfold claim150; intro R _ I _ _ A B; exact Matrix.trace_add A B⟩
theorem proof151 : obligation151 := ⟨True.intro, by
  unfold claim151; intro R _ I _ _ A B; exact Matrix.det_transpose A⟩
theorem proof152 : obligation152 := ⟨True.intro, by
  unfold claim152; intro R _ I _ _ A B h; exact h.isSymm⟩
theorem proof153 : obligation153 := ⟨True.intro, by
  unfold claim153; intro R _ I _ _ A B; exact Matrix.transpose_transpose A⟩
theorem proof154 : obligation154 := ⟨True.intro, by
  unfold claim154; intro R _ I _ _ A B; exact Matrix.trace_mul_comm A B⟩
theorem proof155 : obligation155 := ⟨True.intro, by
  unfold claim155; intro R _ I _ _ A B i; rfl⟩
theorem proof156 : obligation156 := ⟨True.intro, by
  unfold claim156; intro R _ I _ _ A B; exact Matrix.hadamard_comm A B⟩
theorem proof157 : obligation157 := ⟨True.intro, by
  unfold claim157; intro R _ I _ _ A B h
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  rwa [Matrix.det_transpose]⟩
theorem proof158 : obligation158 := ⟨True.intro, by
  unfold claim158; intro R _ _ I _ _ A h
  rw [Matrix.isUnit_iff_isUnit_det] at h
  exact Matrix.nondegenerate_of_det_ne_zero h.ne_zero⟩
theorem proof159 : obligation159 := ⟨True.intro, by
  unfold claim159; intro R _ n _ I _ _ _ A; exact Matrix.det_transpose A⟩
theorem proof160 : obligation160 := ⟨True.intro, by
  unfold claim160; intro R _ n _ I _ _ _ A B; exact Matrix.trace_mul_comm A B⟩
theorem proof161 : obligation161 := ⟨True.intro, by
  unfold claim161; intro R _ _ I _ _ A h; exact h.eq⟩
theorem proof162 : obligation162 := ⟨True.intro, by
  unfold claim162; intro R _ _ I _ _ A; exact Matrix.conjTranspose_conjTranspose A⟩
theorem proof163 : obligation163 := ⟨True.intro, by
  unfold claim163; intro R _ I _ _ A a i; exact Matrix.trace_single_eq_same i a⟩
theorem proof164 : obligation164 := ⟨True.intro, by
  unfold claim164; intro R _ I _ _ A; exact Matrix.charpoly_monic A⟩
theorem proof165 : obligation165 := ⟨True.intro, by
  unfold claim165; intro R _ I _ _ A; exact (Matrix.adjugate_transpose A).symm⟩
theorem proof166 : obligation166 := ⟨True.intro, by
  unfold claim166; intro R _ _ n _ I _ _ h A
  have := Matrix.charpoly_natDegree_eq_dim A
  rw [← h, cardOf, Set.ncard_univ, Nat.card_eq_fintype_card]; exact_mod_cast this⟩

end GapTypes.Proofs
