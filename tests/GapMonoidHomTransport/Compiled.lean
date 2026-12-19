import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting monoid homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidHomTransport/article.tex --lean tests/GapMonoidHomTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidHomTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidHomTransport "article.tex" "fnv1a64:2596ab060da72b40" with GapMonoidHomTransport.vocabulary
