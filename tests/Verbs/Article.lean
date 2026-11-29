import Verbs.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel

/-! # The definitions and claims of `article.tex` as Lean

The article defines verbs (`We say that $x$ dominates $y$ if …`). Each is a Lean definition
named by its words (`dominates`, `strictlyDominates`, `commutesWith`), of its subject and,
if the verb has one, of its object; a verb of the elements of a type that a sentence binds
(the field `types`) takes the type and its classes as its first arguments, `commutesWith :
{G : Type} → [Group G] → G → G → Prop`, and is used at every type with these classes. For
every definition, a Lean definition, and for every claim `K`: `claimK` (what the sentence
says), `meaningfulK` (every term in it is defined) and `obligationK` (its premises imply
both). `Verbs/Statements.lean` compares each statement with the one written by hand. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics Verbs "article.tex"
