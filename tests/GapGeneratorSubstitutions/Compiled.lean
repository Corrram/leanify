import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition of substitutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeneratorSubstitutions/article.tex --lean tests/GapGeneratorSubstitutions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeneratorSubstitutions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeneratorSubstitutions "article.tex" "fnv1a64:c039616109259754" with GapGeneratorSubstitutions.vocabulary
