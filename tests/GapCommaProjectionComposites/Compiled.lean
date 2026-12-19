import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projecting a costructured arrow of the second comma projection.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommaProjectionComposites/article.tex --lean tests/GapCommaProjectionComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommaProjectionComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommaProjectionComposites "article.tex" "fnv1a64:bbe69eaa189d20d2" with GapCommaProjectionComposites.vocabulary
