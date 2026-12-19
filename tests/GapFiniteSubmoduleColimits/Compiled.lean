import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Modules and tensor products as directed limits.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteSubmoduleColimits/article.tex --lean tests/GapFiniteSubmoduleColimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteSubmoduleColimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteSubmoduleColimits "article.tex" "fnv1a64:e20eaa47b3db3b77" with GapFiniteSubmoduleColimits.vocabulary
