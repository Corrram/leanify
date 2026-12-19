import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Prefix operations on trees.
Regenerate the pin with

    lake exe leanify prepare tests/GapTreePrefixes/article.tex --lean tests/GapTreePrefixes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTreePrefixes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTreePrefixes "article.tex" "fnv1a64:07354315c3adda53" with GapTreePrefixes.vocabulary
