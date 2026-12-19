import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering the correspondence of an adjunction from complete data.
Regenerate the pin with

    lake exe leanify prepare tests/GapFullAdjunctionCorrespondenceRecovery/article.tex --lean tests/GapFullAdjunctionCorrespondenceRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFullAdjunctionCorrespondenceRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFullAdjunctionCorrespondenceRecovery "article.tex" "fnv1a64:25ff5820bf3f50ca" with GapFullAdjunctionCorrespondenceRecovery.vocabulary
