import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Testing the structure map of a costructured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCostructuredProperties/article.tex --lean tests/GapRestrictedCostructuredProperties/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCostructuredProperties.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCostructuredProperties "article.tex" "fnv1a64:be935cd6a1422a9f" with GapRestrictedCostructuredProperties.vocabulary
