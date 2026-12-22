import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Indexing a coproduct by maps from a class of objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoproductFamilyValues/article.tex --lean tests/GapCoproductFamilyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoproductFamilyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoproductFamilyValues "article.tex" "fnv1a64:8ea2adaf947eb235" with GapCoproductFamilyValues.vocabulary
