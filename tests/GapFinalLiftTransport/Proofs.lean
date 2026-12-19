import GapFinalLiftTransport.Article

namespace GapFinalLiftTransport.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,A,P,d,X,⟨h⟩,k,e,a⟩
  exact (CategoryTheory.Functor.Final.induction F (d := d) (fun X _ => {a : A X // P X a}) (fun X Y _ _ g _ => e X Y g) (fun X Y _ _ g _ => (e X Y g).symm) (X₀ := X) (k₀ := k) a).property⟩

end GapFinalLiftTransport.Proofs
