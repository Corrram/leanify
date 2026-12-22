import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transported action of a localizer morphism on arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransportedLocalizedMapValues/article.tex --lean tests/GapTransportedLocalizedMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransportedLocalizedMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransportedLocalizedMapValues "article.tex" "fnv1a64:b9675cea88455cd7" with GapTransportedLocalizedMapValues.vocabulary
