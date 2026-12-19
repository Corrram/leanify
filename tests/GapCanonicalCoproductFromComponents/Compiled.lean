import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating the coproduct of all arrows from a class of objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapCanonicalCoproductFromComponents/article.tex --lean tests/GapCanonicalCoproductFromComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCanonicalCoproductFromComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCanonicalCoproductFromComponents "article.tex" "fnv1a64:3d6f7a0901bbdb90" with GapCanonicalCoproductFromComponents.vocabulary
