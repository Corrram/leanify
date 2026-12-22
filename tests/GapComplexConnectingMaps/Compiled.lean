import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Connecting maps in homology and Ext.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexConnectingMaps/article.tex --lean tests/GapComplexConnectingMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexConnectingMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexConnectingMaps "article.tex" "fnv1a64:159b649aad1e412e" with GapComplexConnectingMaps.vocabulary
