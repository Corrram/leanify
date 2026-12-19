import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Partial equivalences of structures.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartialLanguageEquivalences/article.tex --lean tests/GapPartialLanguageEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartialLanguageEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartialLanguageEquivalences "article.tex" "fnv1a64:f439187e7b68acda" with GapPartialLanguageEquivalences.vocabulary
