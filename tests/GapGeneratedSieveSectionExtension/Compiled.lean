import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction after extension to a generated sieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeneratedSieveSectionExtension/article.tex --lean tests/GapGeneratedSieveSectionExtension/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeneratedSieveSectionExtension.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeneratedSieveSectionExtension "article.tex" "fnv1a64:40f55cc61fbca18a" with GapGeneratedSieveSectionExtension.vocabulary
