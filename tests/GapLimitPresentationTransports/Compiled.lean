import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The legs of a transported limit presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapLimitPresentationTransports/article.tex --lean tests/GapLimitPresentationTransports/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLimitPresentationTransports.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLimitPresentationTransports "article.tex" "fnv1a64:599255c61d5a9b27" with GapLimitPresentationTransports.vocabulary
