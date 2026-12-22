import GapRationalPolynomialDescents.Article

namespace GapRationalPolynomialDescents.Proofs
open Leanify.Types
open Polynomial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,r,f⟩
  exact RatFunc.laurentAux_algebraMap r f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,f,⟨z⟩,⟨h⟩,p,⟨q,hq⟩⟩
  exact RatFunc.liftOn'_mk p q f z @h⟩

end GapRationalPolynomialDescents.Proofs
