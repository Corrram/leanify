import Leanify.Meta

/-! # `article.tex`, compiled

A test of other wordings of definitions and statements (`Leanify/Wording.lean`): functions,
sequences, sets and numbers defined in words, solutions of equations, cases, equivalences and
their lists, equality and strict inequality, and assumptions that a result takes by name.
Regenerate the pin with

    lake exe leanify prepare tests/Rephrased/article.tex --lean tests/Rephrased/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field numbers. -/
def Rephrased.vocabulary : Leanify.Vocab := Leanify.Fields.select ["numbers"]

#leanify_article Rephrased "article.tex" "fnv1a64:52922b7dffc43707" with Rephrased.vocabulary
