import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a graded transformation of trifunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedTrifunctorComponents/article.tex --lean tests/GapGradedTrifunctorComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedTrifunctorComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedTrifunctorComponents "article.tex" "fnv1a64:72c724bdc9233604" with GapGradedTrifunctorComponents.vocabulary
