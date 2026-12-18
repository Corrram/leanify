import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Dependent records and fibre counts.
Regenerate the pin with

    lake exe leanify prepare tests/GapMultisetFibres/article.tex --lean tests/GapMultisetFibres/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMultisetFibres.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMultisetFibres "article.tex" "fnv1a64:70809c8e81c2c2ca" with GapMultisetFibres.vocabulary
