import GapUniversalWittPolynomials.Article

namespace GapUniversalWittPolynomials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro i
  let _ : Fact i.1.val.Prime := ⟨i.1.property⟩
  exact constantCoeff_wittPolynomial i.1.val ℤ i.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro i
  let _ : Fact i.1.val.Prime := ⟨i.1.property⟩
  intro h
  rw [h]
  exact WittVector.verschiebungPoly_zero⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro i
  let _ : Fact i.1.val.Prime := ⟨i.1.property⟩
  exact WittVector.map_frobeniusPoly i.1.val i.2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro i
  let _ : Fact i.1.val.Prime := ⟨i.1.property⟩
  exact WittVector.wittPolyProd_vars i.1.val i.2⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro i
  let _ : Fact i.1.val.Prime := ⟨i.1.property⟩
  exact WittVector.polyOfInterest_vars i.1.val i.2⟩

end GapUniversalWittPolynomials.Proofs
