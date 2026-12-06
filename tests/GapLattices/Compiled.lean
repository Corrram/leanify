import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): classes of lattices and of complete partial orders (Heyting algebras and their duals,
complete Boolean algebras, frames and coframes, complete semilattices), the modular laws, and
irreducible and prime elements and sublattices of a lattice.
Regenerate the pin with

    lake exe leanify prepare tests/GapLattices/article.tex --lean tests/GapLattices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLattices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLattices "article.tex" "fnv1a64:1791bf77ded2e966" with GapLattices.vocabulary
