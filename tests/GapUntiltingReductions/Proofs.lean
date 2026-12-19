import GapUntiltingReductions.Article

namespace GapUntiltingReductions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,p,⟨h⟩,⟨u⟩,⟨d⟩,x,y⟩
  exact map_mul PreTilt.untilt x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,p,⟨h⟩,⟨u⟩,⟨d⟩,x⟩
  exact PreTilt.mk_untilt_eq_coeff_zero x⟩

end GapUntiltingReductions.Proofs
