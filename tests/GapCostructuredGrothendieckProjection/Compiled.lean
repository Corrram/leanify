import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projecting a costructured arrow family.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredGrothendieckProjection/article.tex --lean tests/GapCostructuredGrothendieckProjection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredGrothendieckProjection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredGrothendieckProjection "article.tex" "fnv1a64:056aca60f8fc64f6" with GapCostructuredGrothendieckProjection.vocabulary
