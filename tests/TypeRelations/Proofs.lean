import TypeRelations.Article
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

/-! # Proofs of the claims of `article.tex`

The quotient of a type by an equivalence relation, of the vocabulary and of the article.
The proofs use Mathlib's lemmas about the structures that the statements name.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace TypeRelations.Proofs
open TypeRelations Leanify.Types

/-! The quotient by an equivalence relation: Lean's lemmas about `Quotient`. -/

theorem proof0 : obligation0 := ⟨True.intro, fun _ s _ _ h => s.iseqv.symm h⟩

theorem proof1 : obligation1 := ⟨True.intro, fun _ _ h => ⟨h.1, h.2.1 _ _, h.2.2 _ _ _⟩⟩

theorem proof2 : obligation2 :=
  ⟨True.intro, fun _ _ _ _ => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, fun _ _ q => Quot.exists_rep q⟩

theorem proof4 : obligation4 :=
  ⟨True.intro, fun _ _ _ _ g h x y hxy => (h x).symm.trans ((congrArg g (Quotient.sound hxy)).trans (h y))⟩

theorem proof5 : obligation5 :=
  ⟨True.intro, fun _ _ g x => (Quot.exists_rep (g (Quotient.mk _ x))).imp fun _ h => h.symm⟩

/-! A relation that the article defines. That it is an equivalence relation is a claim of
the article, and an obligation of every claim about the quotient by it. A map defined on
the classes by its values on representatives is `Quotient.lift`. -/

theorem defined0 : wellDefined0 := True.intro

theorem defined1 : wellDefined1 := True.intro

theorem defined2 : wellDefined2 := True.intro

theorem sameValue {X Y : Type} (f : X → Y) : Equivalence (fun x y : X => f x = f y) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

theorem proof6 : obligation6 := ⟨True.intro, fun _ _ f => sameValue f⟩

theorem proof7 : obligation7 :=
  ⟨fun _ _ f _ _ _ _ _ => sameValue f, fun _ _ _ _ _ _ => ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩⟩

theorem proof8 : obligation8 :=
  ⟨fun _ _ f _ _ _ _ _ => sameValue f, fun _ _ f _ => ⟨Quotient.lift f (fun _ _ e => e), fun _ => rfl⟩⟩

theorem proof9 : obligation9 :=
  ⟨fun _ _ f _ _ _ _ _ => sameValue f, fun _ _ _ _ g hg q r e => by
    obtain ⟨a, rfl⟩ := Quot.exists_rep q
    obtain ⟨b, rfl⟩ := Quot.exists_rep r
    exact Quotient.sound ((hg a).symm.trans (e.trans (hg b)))⟩

theorem proof10 : obligation10 := ⟨True.intro, fun _ _ _ f hf => ⟨Quotient.lift f hf, fun _ => rfl⟩⟩

theorem proof11 : obligation11 :=
  ⟨True.intro, fun _ _ _ _ _ hg q _ => by
    obtain ⟨a, rfl⟩ := Quot.exists_rep q
    exact ⟨a, hg a⟩⟩

end TypeRelations.Proofs
