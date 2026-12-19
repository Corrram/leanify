import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal extension to the original target.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiUniversalOriginalValues/article.tex --lean tests/GapKaroubiUniversalOriginalValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiUniversalOriginalValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiUniversalOriginalValues "article.tex" "fnv1a64:7345e0ecf9aaede3" with GapKaroubiUniversalOriginalValues.vocabulary
