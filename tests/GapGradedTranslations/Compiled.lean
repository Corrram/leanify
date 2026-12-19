import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Translation and reversal of degrees.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedTranslations/article.tex --lean tests/GapGradedTranslations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedTranslations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedTranslations "article.tex" "fnv1a64:7ff43e6969f2feb7" with GapGradedTranslations.vocabulary
