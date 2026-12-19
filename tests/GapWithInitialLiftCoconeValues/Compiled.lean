import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering the cone legs after adjoining an initial object.
Regenerate the pin with

    lake exe leanify prepare tests/GapWithInitialLiftCoconeValues/article.tex --lean tests/GapWithInitialLiftCoconeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWithInitialLiftCoconeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWithInitialLiftCoconeValues "article.tex" "fnv1a64:2f7eba82536e7e47" with GapWithInitialLiftCoconeValues.vocabulary
