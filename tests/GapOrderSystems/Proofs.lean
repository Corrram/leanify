import GapOrderSystems.Article

namespace GapOrderSystems.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X _ a x y ⟨rfl, h⟩
  exact Booleanisation.liftLatticeHom_injective h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X _ a x rfl
  exact a.prop⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ a b x y h
  rw [h.1, h.2]
  exact ofBoolAlg_inf a b⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ a b x y h
  rw [h.1, h.2]
  exact ofBoolRing_mul a b⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X _ Y _ f
  apply Subtype.ext
  change (f.val.map (Equiv.prodComm X Y).toEmbedding).map (Equiv.prodComm Y X).toEmbedding = f.val
  rw [Finset.map_map]
  exact Finset.map_refl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X _ _ _ C x h hx
  exact C.property (h.symm.trans (MulArchimedeanClass.mk_eq_top_iff.mpr hx))⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X _ D e _
  let _ := e.1.successors
  exact e.2.2.nat⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro X _ D u _
  rfl⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  rintro X _ _ _ D S rfl
  let _ := D.ringK
  let _ := D.orderK
  let _ := D.ordRing
  let _ := D.arch
  let _ := D.moduleX
  let _ := D.ordered
  let _ := D.addR
  let _ := D.orderR
  let _ := D.moduleR
  exact D.seed.disjoint_ball_stratum⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro X _ _ _ D ⟨d, f⟩ _
  let _ := d.ringK
  let _ := d.orderK
  let _ := d.ordRing
  let _ := d.arch
  let _ := d.moduleX
  let _ := d.ordered
  let _ := d.addR
  let _ := d.orderR
  let _ := d.moduleR
  exact f.property.strictMono.injective⟩

end GapOrderSystems.Proofs
