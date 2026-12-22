import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The chosen component of a parametrized adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapParametrizedAdjointComponents/article.tex --lean tests/GapParametrizedAdjointComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapParametrizedAdjointComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapParametrizedAdjointComponents "article.tex" "fnv1a64:a81f0a1a41104a97" with GapParametrizedAdjointComponents.vocabulary
