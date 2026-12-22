import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Subtrees of a rooted tree.
Regenerate the pin with

    lake exe leanify prepare tests/GapRootedTreeRestrictions/article.tex --lean tests/GapRootedTreeRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRootedTreeRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRootedTreeRestrictions "article.tex" "fnv1a64:ca785f4738fd20d9" with GapRootedTreeRestrictions.vocabulary
