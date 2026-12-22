import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isomorphisms of categorical cospans.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoricalCospanIsomorphisms/article.tex --lean tests/GapCategoricalCospanIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoricalCospanIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoricalCospanIsomorphisms "article.tex" "fnv1a64:be1e3363bd2e33a4" with GapCategoricalCospanIsomorphisms.vocabulary
