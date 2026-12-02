import TypeSeqs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `TypeSeqs.certificate`: every verified claim of `article.tex` holds.
`TypeSeqs.verifiedK : meaningfulK ∧ claimK` is then claim `K`, as the translator states it.
The command also writes `article.leanify.json` (for the reader and the diagnostics) and
`article.leanify.tex` (for the margin marks of `leanify.sty`). -/

#leanify_certify TypeSeqs "article.tex" using TypeSeqs.Proofs
