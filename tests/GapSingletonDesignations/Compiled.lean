import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Singletons.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingletonDesignations/article.tex --lean tests/GapSingletonDesignations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingletonDesignations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingletonDesignations "article.tex" "fnv1a64:3ece214bc3818012" with GapSingletonDesignations.vocabulary
