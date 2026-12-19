import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Direct action of a localizer morphism on arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectLocalizedMapValues/article.tex --lean tests/GapDirectLocalizedMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectLocalizedMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectLocalizedMapValues "article.tex" "fnv1a64:7513a8462f2a86a4" with GapDirectLocalizedMapValues.vocabulary
