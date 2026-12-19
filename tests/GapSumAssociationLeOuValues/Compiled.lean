import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left outer summand of an associativity comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumAssociationLeOuValues/article.tex --lean tests/GapSumAssociationLeOuValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumAssociationLeOuValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumAssociationLeOuValues "article.tex" "fnv1a64:083f62edeb192f81" with GapSumAssociationLeOuValues.vocabulary
