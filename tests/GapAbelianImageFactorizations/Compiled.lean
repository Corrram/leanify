import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The strong epimorphism and monomorphism of the abelian image.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianImageFactorizations/article.tex --lean tests/GapAbelianImageFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianImageFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianImageFactorizations "article.tex" "fnv1a64:9e99b662afb8ddda" with GapAbelianImageFactorizations.vocabulary
