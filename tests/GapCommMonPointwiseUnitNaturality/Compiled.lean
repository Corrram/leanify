import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the unit for the pointwise commutative monoid equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommMonPointwiseUnitNaturality/article.tex --lean tests/GapCommMonPointwiseUnitNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommMonPointwiseUnitNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommMonPointwiseUnitNaturality "article.tex" "fnv1a64:1dd7c7933fdcbb55" with GapCommMonPointwiseUnitNaturality.vocabulary
