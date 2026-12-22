import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lookup in finite dictionaries.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteDictionaryLookups/article.tex --lean tests/GapFiniteDictionaryLookups/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteDictionaryLookups.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteDictionaryLookups "article.tex" "fnv1a64:f407c1a47ed0b40d" with GapFiniteDictionaryLookups.vocabulary
