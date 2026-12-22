import GapSymmetricPartitionLaws.Article

namespace GapSymmetricPartitionLaws.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,t,d,n,⟨h⟩⟩
  exact MvPolynomial.esymmPart_indiscrete I R n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,t,d,n,⟨h⟩⟩
  exact MvPolynomial.hsymmPart_indiscrete I R n⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,I,t,d,n,⟨h⟩⟩
  exact MvPolynomial.psumPart_indiscrete I R h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,I,t,d,n,μ⟩
  exact MvPolynomial.msymm_isSymmetric I R μ⟩

end GapSymmetricPartitionLaws.Proofs
