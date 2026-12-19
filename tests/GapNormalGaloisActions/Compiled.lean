import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The action of a quotient Galois group.
Regenerate the pin with

    lake exe leanify prepare tests/GapNormalGaloisActions/article.tex --lean tests/GapNormalGaloisActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNormalGaloisActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNormalGaloisActions "article.tex" "fnv1a64:c0e8a0ceae731b8f" with GapNormalGaloisActions.vocabulary
