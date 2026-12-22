import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal maps of localized rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationUniversality/article.tex --lean tests/GapLocalizationUniversality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationUniversality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationUniversality "article.tex" "fnv1a64:bad21b7f39d24195" with GapLocalizationUniversality.vocabulary
