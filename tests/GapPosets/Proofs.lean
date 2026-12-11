import GapPosets.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPosets.Proofs
open GapPosets Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ a; exact btw_rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ a b c h; exact btw_of_sbtw h⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ a b; exact Set.left_mem_cIcc a b⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ a b c h; exact Set.mem_cIcc.mpr (btw_of_sbtw (Set.mem_cIoo.mp h))⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro L _ _ a b; exact inf_le_left⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ _ a; exact le_refl a⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ _ a; exact le_refl a⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X _ _ a; exact le_refl a⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro L _ a _; exact le_refl a⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro L _ a; exact Coheyting.boundary_le⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro L _ a; exact Coheyting.boundary_le_hnot⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro L _ a b; exact le_himp⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro L _ a b; exact bihimp_comm a b⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ A h; exact h.isCofinal⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ A h; exact h.dirSupClosed⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ A B h hA; exact hA.mono h⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ A B h; exact h.1.inter h.2⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X _ A B h; exact h.1.union h.2⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X _ A B h; exact h.1.inter h.2⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro X _ A B h; exact h.1.inter h.2⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro L _ A hA B hB; exact hA.mono hB⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro L _ _ A hA B hB; exact Set.Intersecting.mono hB hA⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro X _ A hA B hB; exact Set.Pairwise.mono hB hA⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro X _ A a ha; exact ⟨a, ha, le_rfl⟩⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro X _ A B h a ha; exact ⟨a, h a ha, le_rfl⟩⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro X _ A a ha; exact ⟨ha, fun b _ hb => hb⟩⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro X _ A B h s hs; exact (h hs).1⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro X _ A x hx; exact Set.self_mem_ordConnectedComponent.mpr hx⟩
theorem proof28 : obligation28 := ⟨True.intro, by
  unfold claim28; intro X _ Y _ f h; exact h.strictMono⟩
theorem proof29 : obligation29 := ⟨True.intro, by
  unfold claim29; intro X _ Y _ f h; exact h.monotone⟩
theorem proof30 : obligation30 := ⟨True.intro, by
  unfold claim30; intro X _ Y _ f g h y y' hy; exact (h y).mono (h y') (fun x hx => le_trans hx hy)⟩

end GapPosets.Proofs
