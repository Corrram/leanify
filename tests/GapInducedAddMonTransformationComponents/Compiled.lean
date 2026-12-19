import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of an induced transformation on additive monoid objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedAddMonTransformationComponents/article.tex --lean tests/GapInducedAddMonTransformationComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedAddMonTransformationComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedAddMonTransformationComponents "article.tex" "fnv1a64:bb994a270e8ad97f" with GapInducedAddMonTransformationComponents.vocabulary
