import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the indexing functor of a right extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightExtensionEquivalence/article.tex --lean tests/GapRightExtensionEquivalence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightExtensionEquivalence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightExtensionEquivalence "article.tex" "fnv1a64:032b84fdf00e8329" with GapRightExtensionEquivalence.vocabulary
