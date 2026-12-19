import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Product embeddings from relation isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapLexicographicTransport/article.tex --lean tests/GapLexicographicTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLexicographicTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLexicographicTransport "article.tex" "fnv1a64:098ffa2345542dc5" with GapLexicographicTransport.vocabulary
