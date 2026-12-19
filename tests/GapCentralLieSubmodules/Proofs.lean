import GapCentralLieSubmodules.Article

namespace GapCentralLieSubmodules.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ L _ _ x
  let d := x.val
  let _ := d.2.val
  let _ := d.2.property
  exact fun _ hv => LieModule.lowerCentralSeriesLast_le_max_triv R L d.1 hv⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ L _ _ b x _
  let d := x.1
  let _ := d.2.val
  let _ := d.2.property
  rintro ⟨k,h⟩
  change x.2.normalizer = x.2
  rw [← h k le_rfl, ← LieSubmodule.ucs_succ]
  exact (h (k+1) (Nat.le_succ k)).trans (h k le_rfl).symm⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ L _ _ b x _
  let d := x.1
  let _ := d.2.val
  let _ := d.2.property
  intro H h
  exact fun v hv y => h v hv y.val⟩

end GapCentralLieSubmodules.Proofs
