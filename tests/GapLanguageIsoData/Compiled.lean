import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Language equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapLanguageIsoData/article.tex --lean tests/GapLanguageIsoData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLanguageIsoData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLanguageIsoData "article.tex" "fnv1a64:11fcb0a5b5be4265" with GapLanguageIsoData.vocabulary
