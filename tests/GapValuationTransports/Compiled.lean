import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Valuations under extension of scalars.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuationTransports/article.tex --lean tests/GapValuationTransports/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuationTransports.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuationTransports "article.tex" "fnv1a64:4130182dda0bd21a" with GapValuationTransports.vocabulary
