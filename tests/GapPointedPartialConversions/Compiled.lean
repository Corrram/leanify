import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The equivalence of partial functions and pointed sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointedPartialConversions/article.tex --lean tests/GapPointedPartialConversions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointedPartialConversions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointedPartialConversions "article.tex" "fnv1a64:6f2eb02aed36a090" with GapPointedPartialConversions.vocabulary
