import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the transformation induced on commutative monoid objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommMonLiftedTransComponents/article.tex --lean tests/GapCommMonLiftedTransComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommMonLiftedTransComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommMonLiftedTransComponents "article.tex" "fnv1a64:41f14f39433e9858" with GapCommMonLiftedTransComponents.vocabulary
