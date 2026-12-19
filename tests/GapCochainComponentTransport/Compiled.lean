import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of cochain components.
Regenerate the pin with

    lake exe leanify prepare tests/GapCochainComponentTransport/article.tex --lean tests/GapCochainComponentTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCochainComponentTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCochainComponentTransport "article.tex" "fnv1a64:f5023298bc56128e" with GapCochainComponentTransport.vocabulary
