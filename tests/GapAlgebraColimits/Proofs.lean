import GapAlgebraColimits.Article

namespace GapAlgebraColimits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X _ D u _ x _ rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X _ D u _ x _ rfl
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X _ D u _ x _ rfl
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro X _ D ⟨d, x⟩ _
  let _ := Classical.typeDecidableEq X
  exact congrArg (Sigma.mk d) (neg_neg x)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro R _ X u p _ rfl
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X D x _
  exact PresentedMonoid.surjective_mk x.2⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X D x _
  exact PresentedAddMonoid.surjective_mk x.2⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro X M x _ i rfl
  exact congrArg (Sigma.mk M) (M.toCoxeterSystem.inv_simple i)⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro R _ X _ _ d i j
  let _ := d.addM
  let _ := d.addN
  let _ := d.modM
  let _ := d.modN
  exact d.data.pairingMatrix i j⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro X _ d z _ x y ⟨rfl, h⟩
  let _ := d.field
  let _ := d.order
  let _ := d.strict
  let _ := d.abs
  exact CauSeq.Completion.ofRat_injective (abv := d.abv) (eq_of_heq (Sigma.mk.inj h).2)⟩

end GapAlgebraColimits.Proofs
