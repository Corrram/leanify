import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coherence maps of categorical actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionCoherenceMaps/article.tex --lean tests/GapActionCoherenceMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionCoherenceMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionCoherenceMaps "article.tex" "fnv1a64:93cc491e43c91682" with GapActionCoherenceMaps.vocabulary
