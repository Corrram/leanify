import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections of the pullback diagram of a covering family.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrecoverPullbackSectionValues/article.tex --lean tests/GapPrecoverPullbackSectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrecoverPullbackSectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrecoverPullbackSectionValues "article.tex" "fnv1a64:add824bbe86f6685" with GapPrecoverPullbackSectionValues.vocabulary
