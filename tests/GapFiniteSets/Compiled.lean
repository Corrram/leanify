import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Infima, suprema, greatest common divisors, energies and extreme elements over a finite subset, stated through the finite set of Mathlib.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteSets/article.tex --lean tests/GapFiniteSets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteSets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteSets "article.tex" "fnv1a64:a7f4954c47dda464" with GapFiniteSets.vocabulary
