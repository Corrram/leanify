import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger about small categories of an article: functors between two categories (`Let $F\colon C\to D$ be a functor.`, `F(X)`, `F(f)`, `G\circ F`, the identity functor, full, faithful, essentially surjective, an equivalence of categories, adjoints, preserving and reflecting limits), canonical isomorphisms by their morphisms (associator, unitors, braidings), the opposite category `C^{\mathrm{op}}` stated as Mathlib's `Cᵒᵖ` (objects and morphisms with `^{\mathrm{op}}`, functors from `C^{\mathrm{op}}`), and relations of functors and of categories (`naturally isomorphic to`, `left adjoint to`, `right adjoint to`, `equivalent as a category to`).
Regenerate the pin with

    lake exe leanify prepare tests/GapCatU1/article.tex --lean tests/GapCatU1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatU1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatU1 "article.tex" "fnv1a64:19edbe693c5d87a9" with GapCatU1.vocabulary
