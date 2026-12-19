import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functions of Archimedean classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedClassRules/article.tex --lean tests/GapOrderedClassRules/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedClassRules.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedClassRules "article.tex" "fnv1a64:46af519a2e0d6128" with GapOrderedClassRules.vocabulary
