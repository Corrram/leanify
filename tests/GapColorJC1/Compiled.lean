import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, the tail, batch JC3): proper colorings, components outside a set of vertices, edge labelings.
Regenerate the pin with

    lake exe leanify prepare tests/GapColorJC1/article.tex --lean tests/GapColorJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColorJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColorJC1 "article.tex" "fnv1a64:2659b22ebf8c4ee3" with GapColorJC1.vocabulary
