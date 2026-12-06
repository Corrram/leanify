import TypeDomains.Article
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

A subset of a type as the domain and the codomain of maps, and as a type of its own.
The proofs use Mathlib's lemmas about the structures that the statements name.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace TypeDomains.Proofs
open TypeDomains Leanify.Types

/-! A set as a domain: the statements are about Lean's subtypes. -/

theorem proof0 : obligation0 := ⟨True.intro, fun _ _ _ _ hf _ _ h => congrArg Subtype.val (hf h)⟩

theorem proof1 : obligation1 := ⟨True.intro, fun _ _ _ f h => (f h).2⟩

theorem proof2 : obligation2 := ⟨True.intro, fun _ _ _ _ f x => (f (f x)).2⟩

theorem proof3 : obligation3 := ⟨True.intro, fun _ _ _ _ hg b => (hg b).imp fun _ e => congrArg Subtype.val e⟩

theorem proof4 : obligation4 := ⟨True.intro, fun _ _ _ _ hf h => (hf.2 h).imp fun _ e => congrArg Subtype.val e⟩

theorem proof5 : obligation5 := ⟨True.intro, fun _ _ a f => (f a).2⟩

/-! The definition asks nothing to be defined. -/

theorem defined0 : wellDefined0 := True.intro

theorem proof6 : obligation6 := ⟨True.intro, fun _ _ _ f ⟨_, _, h⟩ a b => (h (f a) (f b)).trans (h a b)⟩

theorem proof7 : obligation7 := ⟨True.intro, fun _ _ _ hf _ _ h _ => by rw [hf h]⟩

theorem proof8 : obligation8 := ⟨True.intro, fun _ _ f B h => ⟨f B, h B⟩⟩

theorem proof9 : obligation9 := ⟨True.intro, fun _ _ _ h x => add_pos_of_nonneg_of_pos (h x) one_pos⟩

/-! A set that a formula names: its definition asks nothing, and an element of the subtype has
the property. -/

theorem defined1 : wellDefined1 := True.intro

theorem defined2 : wellDefined2 := True.intro

theorem proof10 : obligation10 := ⟨True.intro, fun _ _ g s => (g s).2⟩

theorem proof11 : obligation11 := ⟨fun _ _ _ _ hr _ _ => hr, fun _ _ _ _ _ f x => (f x).2⟩

/-! A subset of the set. The image of a subset is meaningful because the subset is in the set:
every element of it is an element of the subtype. -/

theorem proof12 : obligation12 := ⟨True.intro, fun _ _ f _ _ c _ => (f c).2⟩

theorem proof13 : obligation13 :=
  ⟨fun _ _ _ _ _ hC _ hD _ => ⟨fun p hp => ⟨⟨p, hC p hp⟩, rfl⟩, fun _ p hp => ⟨⟨p, hD p hp⟩, rfl⟩⟩,
   fun _ _ f hf _ hC _ _ h x hx => by
    obtain ⟨d, hd, e⟩ := h (f ⟨x, hC x hx⟩) ⟨⟨x, hC x hx⟩, hx, rfl⟩
    have hdx := hf e
    subst hdx
    exact hd⟩

theorem proof14 : obligation14 :=
  ⟨fun _ _ _ _ hC _ b hb => ⟨⟨b, hC b hb⟩, rfl⟩,
   fun _ _ _ _ _ k hk => by
    obtain ⟨a, _, rfl⟩ := hk
    exact a.2⟩

end TypeDomains.Proofs
