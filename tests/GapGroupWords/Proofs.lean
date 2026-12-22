import GapGroupWords.Article

namespace GapGroupWords.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro G _ D T _ ⟨t, u⟩ hu ⟨s, v⟩ hv h
  change t = T at hu
  change s = T at hv
  subst t s
  change (⟨T.1, u.prod T.1.iso⟩ : HnnElement G) = ⟨T.1, v.prod T.1.iso⟩ at h
  exact congrArg (Sigma.mk T) (HNNExtension.NormalWord.prod_injective T.1.iso T.2 (eq_of_heq (Sigma.mk.inj h).2))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro G _ D T _ u _ w _ x _ ⟨rfl, rfl⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  classical
  rintro G _ D ⟨d, w⟩ _ x _ rfl
  let _ := d.groups
  exact congrArg (Sigma.mk d) ((Monoid.PushoutI.NormalWord.equiv (d := d.transversals)).apply_symm_apply w)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro G _ D p _ q _ rfl
  let _ := p.1.groups
  exact p.2.2.fstIdx_ne⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro G _ D p _ q _ rfl
  let _ := p.1.groups
  exact p.2.2.fstIdx_ne⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro R _ I _ _ t A rfl
  exact (TransvectionMatrix t).2.2⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro R _ I _ _ x
  exact inv_inv x⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro I J A
  rfl⟩

end GapGroupWords.Proofs
