import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, the tail, batch JC3): hypergraphs, their adjacencies, loops and images.
Regenerate the pin with

    lake exe leanify prepare tests/GapHyperJC2/article.tex --lean tests/GapHyperJC2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHyperJC2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHyperJC2 "article.tex" "fnv1a64:3129f873297a48fa" with GapHyperJC2.vocabulary
