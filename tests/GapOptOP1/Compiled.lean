import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (wave 3 of full Mathlib support, 2026-12-10) that need `Option`: an `Option`-valued function read as a partial function (decoding, the first entry maximizing a map, the minimal square factor, the partial inverse of an injective map, the unique element of a multiset in a set), an `Option`-valued argument said as a map with a domain set (partial inverses, partial images of multisets), and optional elements of a type (Mathlib `Option X`).
Regenerate the pin with

    lake exe leanify prepare tests/GapOptOP1/article.tex --lean tests/GapOptOP1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOptOP1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOptOP1 "article.tex" "fnv1a64:c5f00e34439750ba" with GapOptOP1.vocabulary
