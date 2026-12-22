import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composing transformations over a base.
Regenerate the pin with

    lake exe leanify prepare tests/GapBasedTransformationCompositions/article.tex --lean tests/GapBasedTransformationCompositions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBasedTransformationCompositions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBasedTransformationCompositions "article.tex" "fnv1a64:db347c5312c7bd38" with GapBasedTransformationCompositions.vocabulary
