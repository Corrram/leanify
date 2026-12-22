import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Overlap maps in a locally directed diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeDirectedOverlaps/article.tex --lean tests/GapSchemeDirectedOverlaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeDirectedOverlaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeDirectedOverlaps "article.tex" "fnv1a64:1855051f5cce7835" with GapSchemeDirectedOverlaps.vocabulary
