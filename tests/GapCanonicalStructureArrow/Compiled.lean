import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A designated structure morphism retains its underlying arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapCanonicalStructureArrow/article.tex --lean tests/GapCanonicalStructureArrow/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCanonicalStructureArrow.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCanonicalStructureArrow "article.tex" "fnv1a64:973ab0fb3484eddd" with GapCanonicalStructureArrow.vocabulary
