import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Regular scalars, torsion, projections, incidence configurations, unique differentiability, integral curves, Freiman homomorphisms, reducibility.
Regenerate the pin with

    lake exe leanify prepare tests/GapTailB3/article.tex --lean tests/GapTailB3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTailB3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTailB3 "article.tex" "fnv1a64:f899ef7a0e8e40b3" with GapTailB3.vocabulary
