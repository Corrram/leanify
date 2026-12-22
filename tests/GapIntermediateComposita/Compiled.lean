import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Disjoint intermediate fields and their composita.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntermediateComposita/article.tex --lean tests/GapIntermediateComposita/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntermediateComposita.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntermediateComposita "article.tex" "fnv1a64:2ea0c3fb8382b224" with GapIntermediateComposita.vocabulary
