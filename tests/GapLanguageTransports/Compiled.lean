import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport across equivalent languages.
Regenerate the pin with

    lake exe leanify prepare tests/GapLanguageTransports/article.tex --lean tests/GapLanguageTransports/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLanguageTransports.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLanguageTransports "article.tex" "fnv1a64:5b4fb47e61a7f7c4" with GapLanguageTransports.vocabulary
