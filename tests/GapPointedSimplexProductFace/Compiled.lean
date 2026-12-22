import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The middle face gives the product of two pointed simplices.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointedSimplexProductFace/article.tex --lean tests/GapPointedSimplexProductFace/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointedSimplexProductFace.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointedSimplexProductFace "article.tex" "fnv1a64:acdf29498d0cd06b" with GapPointedSimplexProductFace.vocabulary
