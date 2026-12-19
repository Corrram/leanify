import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Eisenstein series and their values.
Regenerate the pin with

    lake exe leanify prepare tests/GapEisensteinFormValues/article.tex --lean tests/GapEisensteinFormValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEisensteinFormValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEisensteinFormValues "article.tex" "fnv1a64:36dbacb60c9f9379" with GapEisensteinFormValues.vocabulary
