import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Differentiating defining relations.
Regenerate the pin with

    lake exe leanify prepare tests/GapDifferentialsOfRelations/article.tex --lean tests/GapDifferentialsOfRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDifferentialsOfRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDifferentialsOfRelations "article.tex" "fnv1a64:5ad74c9ed0b741bc" with GapDifferentialsOfRelations.vocabulary
