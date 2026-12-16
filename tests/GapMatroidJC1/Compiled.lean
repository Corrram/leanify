import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, round 1, batch JC1): matroids: independent sets, bases, circuits, flats, closures, ranks, loops, minors, duals, images.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatroidJC1/article.tex --lean tests/GapMatroidJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatroidJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatroidJC1 "article.tex" "fnv1a64:e2f7e20efd15dd3a" with GapMatroidJC1.vocabulary
