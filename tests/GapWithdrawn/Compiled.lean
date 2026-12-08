import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Entries that were drafted and withdrawn: scalars said about a module (regular, annihilating, projecting), localization away from an element, supports of an action, reductions of subsets, common points and joining lines, families and relations of two types.
Regenerate the pin with

    lake exe leanify prepare tests/GapWithdrawn/article.tex --lean tests/GapWithdrawn/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWithdrawn.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWithdrawn "article.tex" "fnv1a64:f69fc960fe802f30" with GapWithdrawn.vocabulary
