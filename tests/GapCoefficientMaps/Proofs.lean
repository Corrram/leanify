import GapCoefficientMaps.Article

namespace GapCoefficientMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro t R _ v
  obtain ⟨f, _⟩ := v.2.exists_partition' 1 t.2 (one_ne_zero : (1 : R) ≠ 0) (fun _ => 0)
  exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt (f 0).isLt)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ f
  exact f.char.map_zero_eq_one⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ _ _ x
  let _ := x.ringK
  let _ := x.orderK
  let _ := x.ordRing
  let _ := x.arch
  let _ := x.moduleX
  let _ := x.ordered
  let _ := x.addR
  let _ := x.orderR
  let _ := x.moduleR
  exact x.seed.strictMono_coeff⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rfl⟩

end GapCoefficientMaps.Proofs
