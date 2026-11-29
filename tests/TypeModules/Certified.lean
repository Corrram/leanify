import TypeModules.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `TypeModules.certificate`: every verified claim of `article.tex` holds and
every definition is well defined. `TypeModules.verifiedK : meaningfulK ∧ claimK` is then
claim `K`, as the translator states it. The command also writes
`article.leanify.json` (for the reader and the diagnostics) and `article.leanify.tex` (for the
margin marks of `leanify.sty`). -/

#leanify_certify TypeModules "article.tex" using TypeModules.Proofs
