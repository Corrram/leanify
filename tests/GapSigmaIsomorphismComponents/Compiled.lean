import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison maps on a disjoint union.
Regenerate the pin with

    lake exe leanify prepare tests/GapSigmaIsomorphismComponents/article.tex --lean tests/GapSigmaIsomorphismComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSigmaIsomorphismComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSigmaIsomorphismComponents "article.tex" "fnv1a64:b7b57d53122555d6" with GapSigmaIsomorphismComponents.vocabulary
