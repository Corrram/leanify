import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`), segment D, round 2: more classes of rings, algebras, extensions and modules, and numbers of a number field
(discriminant, unit rank, places, regulator, roots of unity, class number, house).
Regenerate the pin with

    lake exe leanify prepare tests/GapFields/article.tex --lean tests/GapFields/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFields.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFields "article.tex" "fnv1a64:c6e448eac33ae282" with GapFields.vocabulary
