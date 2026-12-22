import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing coordinates before localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulLocalizationTransports/article.tex --lean tests/GapMulLocalizationTransports/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulLocalizationTransports.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulLocalizationTransports "article.tex" "fnv1a64:8557bb8b166fc118" with GapMulLocalizationTransports.vocabulary
