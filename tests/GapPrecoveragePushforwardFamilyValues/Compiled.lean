import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying family of a covering pushforward.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrecoveragePushforwardFamilyValues/article.tex --lean tests/GapPrecoveragePushforwardFamilyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrecoveragePushforwardFamilyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrecoveragePushforwardFamilyValues "article.tex" "fnv1a64:6ef2323b786aa772" with GapPrecoveragePushforwardFamilyValues.vocabulary
