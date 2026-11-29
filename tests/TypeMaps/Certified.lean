import TypeMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `TypeMaps.certificate`: every verified claim of `article.tex` holds and
every definition is well defined. `TypeMaps.verifiedK : meaningfulK ∧ claimK` is then
claim `K`, as the translator states it. The command also writes
`article.leanify.json` (for the reader and the diagnostics) and `article.leanify.tex` (for the
margin marks of `leanify.sty`). -/

#leanify_certify TypeMaps "article.tex" using TypeMaps.Proofs
