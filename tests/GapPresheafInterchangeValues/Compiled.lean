import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of the presheaf interchange diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafInterchangeValues/article.tex --lean tests/GapPresheafInterchangeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafInterchangeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafInterchangeValues "article.tex" "fnv1a64:997bf714af085556" with GapPresheafInterchangeValues.vocabulary
