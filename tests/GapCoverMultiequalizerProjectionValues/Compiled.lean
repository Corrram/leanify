import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projection of a presheaf value into a cover multiequalizer.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverMultiequalizerProjectionValues/article.tex --lean tests/GapCoverMultiequalizerProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverMultiequalizerProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverMultiequalizerProjectionValues "article.tex" "fnv1a64:27273db0c010d077" with GapCoverMultiequalizerProjectionValues.vocabulary
