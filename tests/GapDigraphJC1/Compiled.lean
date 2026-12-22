import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, the tail, batch JC3): digraphs and the simple graphs under them.
Regenerate the pin with

    lake exe leanify prepare tests/GapDigraphJC1/article.tex --lean tests/GapDigraphJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDigraphJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDigraphJC1 "article.tex" "fnv1a64:af0b072e4b4e7a80" with GapDigraphJC1.vocabulary
