import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending a graded algebra map.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedScalarExtension/article.tex --lean tests/GapGradedScalarExtension/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedScalarExtension.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedScalarExtension "article.tex" "fnv1a64:c40c913439ccaf32" with GapGradedScalarExtension.vocabulary
