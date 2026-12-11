import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`), segment A, round 2: circular orders, elements of Heyting algebras, subsets of ordered sets (club sets, sets closed under directed or countable suprema, independent and intersecting sets), and maps between ordered sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapPosets/article.tex --lean tests/GapPosets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPosets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPosets "article.tex" "fnv1a64:faccdd1a11dc4dff" with GapPosets.vocabulary
