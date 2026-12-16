import VerbPhrases.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Library.ComplexModel

/-! # The claims of `article.tex` as the translator states them

Each is compared with the statement written by hand: the two are the same by definition
(`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements VerbPhrases "article.tex"

namespace VerbPhrases.Stated
open Leanify.Types CategoryTheory

example : claim2 = (∀ (G : Type) [Group G] (a b : G), ¬Commute a b → ¬Commute b a) := rfl
example : claim4 = (∀ f g : ℂ → ℂ, JBZeroAtImInftyOf f ∧ JBZeroAtImInftyOf g → JBBoundedAtImInftyOf f) := rfl
example : claim6 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (K : Precoverage C), JFIsCoverageOf K →
    ∀ L : Precoverage C, JFIsCoverageOf L → ∀ J : GrothendieckTopology C,
    K.Generates J ∧ ¬L.Generates J → ¬K = L) := rfl

end VerbPhrases.Stated
