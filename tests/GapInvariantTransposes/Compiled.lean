import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps to and from trivial representations.
Regenerate the pin with

    lake exe leanify prepare tests/GapInvariantTransposes/article.tex --lean tests/GapInvariantTransposes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInvariantTransposes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInvariantTransposes "article.tex" "fnv1a64:98cb4554e043cdbe" with GapInvariantTransposes.vocabulary
