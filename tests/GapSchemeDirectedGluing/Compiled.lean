import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Colimits of locally directed open diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeDirectedGluing/article.tex --lean tests/GapSchemeDirectedGluing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeDirectedGluing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeDirectedGluing "article.tex" "fnv1a64:1f4d6fe5b92e22fb" with GapSchemeDirectedGluing.vocabulary
