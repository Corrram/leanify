import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Partial isomorphisms over a base scheme.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartialSchemeCompositions/article.tex --lean tests/GapPartialSchemeCompositions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartialSchemeCompositions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartialSchemeCompositions "article.tex" "fnv1a64:89abfdd708ccf8a7" with GapPartialSchemeCompositions.vocabulary
