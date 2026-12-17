import GapAlgebraQuotients.Article

namespace GapAlgebraQuotients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro R _ A _ _ p ⟨i,x⟩ _
  exact congrArg (Sigma.mk i) (neg_neg x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ _ _ x
  exact neg_neg x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ i
  exact i.1.2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro F _ E _ _ x
  let _ := x.fieldK
  let _ := x.algK
  exact x.liftMap.emb.injective⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro K _ _ ⟨p,n,x⟩
  let _ : Fact p.1.val.Prime := ⟨p.1.property⟩
  let _ := p.property
  exact congrArg (fun y => (⟨p,n,y⟩ : FiniteExtensionPoint K)) (neg_neg x)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ x
  exact (FGAlgCatSkeleton.eval R x).property⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro M _ a ⟨m,x⟩ _
  exact congrArg (Sigma.mk m) (show (x+x)+(x+x) = 4 • x by rw [show 4 = 2 * 2 by rfl, mul_smul, two_nsmul, two_nsmul])⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro G _ H T _
  obtain ⟨y, _, _⟩ := T.2.property.existsUnique (1 : G)
  exact ⟨y.1.1, y.1.2⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro G _ x
  exact ⟨_, DoubleCoset.out_eq' x.2.2⟩⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro R _ L _ _ E ⟨d,x⟩ _
  let _ := d.lieK
  let _ := d.algK
  exact congrArg (Sigma.mk d) (neg_neg x)⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  rintro R _ e ⟨i,x⟩ _
  exact congrArg (Sigma.mk i) (neg_neg x)⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11
  rintro K _ A _ ⟨a,x⟩ _
  exact congrArg (Sigma.mk a) (show (x*x)*(x*x) = x^4 by rw [show 4 = 2 * 2 by rfl, pow_mul, pow_two, pow_two])⟩

end GapAlgebraQuotients.Proofs
