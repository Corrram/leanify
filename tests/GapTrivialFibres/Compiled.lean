import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Singleton fibres and redundant indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapTrivialFibres/article.tex --lean tests/GapTrivialFibres/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTrivialFibres.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTrivialFibres "article.tex" "fnv1a64:328d5c0cb3cd1b52" with GapTrivialFibres.vocabulary
