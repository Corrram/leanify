import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor ranks and coordinate slices.
Regenerate the pin with

    lake exe leanify prepare tests/GapArrayRanks/article.tex --lean tests/GapArrayRanks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArrayRanks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArrayRanks "article.tex" "fnv1a64:1738f869756b428c" with GapArrayRanks.vocabulary
