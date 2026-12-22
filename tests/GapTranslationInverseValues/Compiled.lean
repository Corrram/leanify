import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Intertwining two translations.
Regenerate the pin with

    lake exe leanify prepare tests/GapTranslationInverseValues/article.tex --lean tests/GapTranslationInverseValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTranslationInverseValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTranslationInverseValues "article.tex" "fnv1a64:08064cc6552c09e1" with GapTranslationInverseValues.vocabulary
