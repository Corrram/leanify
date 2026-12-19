import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Left translations as equivariant endomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutingTranslations/article.tex --lean tests/GapCommutingTranslations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutingTranslations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutingTranslations "article.tex" "fnv1a64:a082f398694340a9" with GapCommutingTranslations.vocabulary
