import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The section determined by a compatible family over a cover of the top.
Regenerate the pin with

    lake exe leanify prepare tests/GapObjectCoverSectionValues/article.tex --lean tests/GapObjectCoverSectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapObjectCoverSectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapObjectCoverSectionValues "article.tex" "fnv1a64:d314ba9946d028be" with GapObjectCoverSectionValues.vocabulary
