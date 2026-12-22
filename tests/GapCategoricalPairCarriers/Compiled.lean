import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and coproducts of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoricalPairCarriers/article.tex --lean tests/GapCategoricalPairCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoricalPairCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoricalPairCarriers "article.tex" "fnv1a64:5ba8ae34c9edf04c" with GapCategoricalPairCarriers.vocabulary
