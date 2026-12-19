import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction to the factors of a polynomial.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductGaloisActions/article.tex --lean tests/GapProductGaloisActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductGaloisActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductGaloisActions "article.tex" "fnv1a64:8c911b54bcc003d5" with GapProductGaloisActions.vocabulary
