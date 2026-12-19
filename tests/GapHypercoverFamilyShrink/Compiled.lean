import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Membership in a family of covers is preserved by shrinking the index type.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverFamilyShrink/article.tex --lean tests/GapHypercoverFamilyShrink/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverFamilyShrink.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverFamilyShrink "article.tex" "fnv1a64:6f9c120242ddd488" with GapHypercoverFamilyShrink.vocabulary
