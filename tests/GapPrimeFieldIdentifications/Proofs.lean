import GapPrimeFieldIdentifications.Article

namespace GapPrimeFieldIdentifications.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  let _ : Fact x.1.val.Prime := ⟨x.1.property⟩
  exact congrArg (fun y : GaloisField x.1.val 1 => (⟨x.1,y⟩ : Leanify.Types.DegreeOneGaloisPoint)) (((GaloisField.equivZmodP x.1.val).symm).commutes x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  let _ : Fact x.1.val.Prime := ⟨x.1.property⟩
  exact congrArg (fun y : GaloisField x.1.val 1 => (⟨x.1,y⟩ : Leanify.Types.DegreeOneGaloisPoint)) ((GaloisField.algEquivGaloisField x.1.val 1 (K := ZMod x.1.val) (by rw [Nat.card_eq_fintype_card, ZMod.card, pow_one])).commutes x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x
  let _ : Fact x.1.val.Prime := ⟨x.1.property⟩
  exact congrArg (fun y : GaloisField x.1.val 1 => (⟨x.1,y⟩ : Leanify.Types.DegreeOneGaloisPoint)) ((GaloisField.algEquivGaloisFieldOfFintype x.1.val 1 (K := ZMod x.1.val) (by rw [ZMod.card, pow_one])).commutes x.2)⟩

end GapPrimeFieldIdentifications.Proofs
