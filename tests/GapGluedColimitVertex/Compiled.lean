import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a chosen local colimit in a scheme gluing diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapGluedColimitVertex/article.tex --lean tests/GapGluedColimitVertex/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGluedColimitVertex.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGluedColimitVertex "article.tex" "fnv1a64:219c83a77b910a0e" with GapGluedColimitVertex.vocabulary
