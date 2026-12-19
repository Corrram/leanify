import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition and reconstruction of bialgebra equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapBialgebraEquivalenceLaws/article.tex --lean tests/GapBialgebraEquivalenceLaws/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBialgebraEquivalenceLaws.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBialgebraEquivalenceLaws "article.tex" "fnv1a64:42e0b706445f1b05" with GapBialgebraEquivalenceLaws.vocabulary
