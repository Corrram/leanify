import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical homology data and isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapCanonicalHomologyTransport/article.tex --lean tests/GapCanonicalHomologyTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCanonicalHomologyTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCanonicalHomologyTransport "article.tex" "fnv1a64:6d8ebe5aae3145a3" with GapCanonicalHomologyTransport.vocabulary
