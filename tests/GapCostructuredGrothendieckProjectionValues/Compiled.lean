import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection of a costructured arrow through a comma category.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredGrothendieckProjectionValues/article.tex --lean tests/GapCostructuredGrothendieckProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredGrothendieckProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredGrothendieckProjectionValues "article.tex" "fnv1a64:0b1be2bf1c1e7a94" with GapCostructuredGrothendieckProjectionValues.vocabulary
