import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting integral elements.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegralTransports/article.tex --lean tests/GapIntegralTransports/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegralTransports.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegralTransports "article.tex" "fnv1a64:8a067f2781cc8ccc" with GapIntegralTransports.vocabulary
