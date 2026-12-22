import GapRackLieProjections.Article

namespace GapRackLieProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X _ u v d ⟨rfl,rfl⟩
  exact Quotient.sound d.2.2.rel⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ u v d _
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ X _ _ b
  let _ := b.1.property
  exact b.2.2.nondegen⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ X _ _ b i
  let _ := b.1.property
  exact (b.2.2.sl2 i).e_ne_zero⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ X _ _ b i
  let _ := b.1.property
  exact (b.2.2.sl2 i).f_ne_zero⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ X _ _ e
  let _ := e.lieK
  let _ := e.algK
  exact e.seq.incl_injective⟩

end GapRackLieProjections.Proofs
