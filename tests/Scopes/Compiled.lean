import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of where a binder, a hypothesis and a domain end: the condition of a binder that opens a claim is not one of a later sentence that does not name its variable, a hypothesis reaches a claim whose binder condition is about its variables, a generic constant between two binders, a list or a trailing phrase after `if and only if`, and a word about functions on the whole line said of a function on an interval. After editing the article, run

    lake exe leanify prepare tests/Scopes/article.tex --lean tests/Scopes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the fields `realfunctions` and `calculus`. -/
def Scopes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["realfunctions", "calculus"]

#leanify_article Scopes "article.tex" "fnv1a64:561d7367b1ef9ec5" with Scopes.vocabulary
