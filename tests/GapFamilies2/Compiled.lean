import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Algebraically independent families, orthogonal idempotents, convex independence, minimal and maximal indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapFamilies2/article.tex --lean tests/GapFamilies2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFamilies2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFamilies2 "article.tex" "fnv1a64:35867420b58decee" with GapFamilies2.vocabulary
