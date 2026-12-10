import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Structures that an article chooses on an object of a category and names (full Mathlib support, batch VY, checkpoint 2): monoid, comonoid, group, bimonoid and Hopf monoid structures (`Let $\mu$ be a monoid structure on $X$`), their structure morphisms, the morphisms compatible with structures on their ends, normal morphisms, exact pairings and adjoint mates of chosen duals, structure morphisms over an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatVY2/article.tex --lean tests/GapCatVY2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatVY2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatVY2 "article.tex" "fnv1a64:8ba0d93d02dfda08" with GapCatVY2.vocabulary
