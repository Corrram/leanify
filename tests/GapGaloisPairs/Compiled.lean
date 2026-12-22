import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

Galois insertions and coinsertions of ordered sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapGaloisPairs/article.tex --lean tests/GapGaloisPairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGaloisPairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGaloisPairs "article.tex" "fnv1a64:7ff3b0427863eefd" with GapGaloisPairs.vocabulary
