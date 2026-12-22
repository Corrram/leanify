import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Injectivity after localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizedInjections/article.tex --lean tests/GapLocalizedInjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizedInjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizedInjections "article.tex" "fnv1a64:33447cdc58f99c98" with GapLocalizedInjections.vocabulary
