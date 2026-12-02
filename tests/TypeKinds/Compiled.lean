import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the nouns and adjectives of the field `types` for the kinds of structure that Mathlib has: rings and fields by a property (`an integral domain`, `a principal ideal domain`, `a Dedekind domain`, `a number field`), properties of groups (`cyclic`, `nilpotent`, `solvable`, `finitely generated`), of topological spaces (`Polish`, `separable`, `normal`, `paracompact`, `$\sigma$-compact`), topological groups and vector spaces, normed algebras and `$C^*$-algebras` with the star `$a^*$`, Lie algebras with the bracket `$[x,y]$`, lattices, measurable spaces and modules; and a noun said of a type that a sentence has bound (`$R$ is an integral domain`). Regenerate the pin with

    lake exe leanify prepare tests/TypeKinds/article.tex --lean tests/TypeKinds/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TypeKinds.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TypeKinds "article.tex" "fnv1a64:6548070c137a7777" with TypeKinds.vocabulary
