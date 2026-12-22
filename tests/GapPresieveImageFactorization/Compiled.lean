import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization of an arrow in a pushed forward presieve through an image object.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresieveImageFactorization/article.tex --lean tests/GapPresieveImageFactorization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresieveImageFactorization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresieveImageFactorization "article.tex" "fnv1a64:9437764cb0ce2f41" with GapPresieveImageFactorization.vocabulary
