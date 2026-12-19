import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting a partial lift to an earlier stage.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartialLiftRestrictions/article.tex --lean tests/GapPartialLiftRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartialLiftRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartialLiftRestrictions "article.tex" "fnv1a64:23ca202559ffcb39" with GapPartialLiftRestrictions.vocabulary
