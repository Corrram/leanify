import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger about short complexes of a category with zero morphisms said by their two morphisms (`$f$ is exact before $g$`, `$f$ is short exact before $g$`: `(ShortComplex.mk f g w).Exact`, `ShortExact`), with their opposites.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatU7/article.tex --lean tests/GapCatU7/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatU7.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatU7 "article.tex" "fnv1a64:74bdaee38108bd6d" with GapCatU7.vocabulary
