import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, the tail, batch JC4): order duality, forgetful functors, the free constructions on ordered sets and pointed sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrdFunJC1/article.tex --lean tests/GapOrdFunJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrdFunJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrdFunJC1 "article.tex" "fnv1a64:c7ef965f8100b640" with GapOrdFunJC1.vocabulary
