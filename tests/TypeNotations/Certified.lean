import TypeNotations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `TypeNotations.certificate`: every verified claim of `article.tex` holds.
`TypeNotations.verifiedK : meaningfulK ∧ claimK` is then claim `K`, as the translator states
it. The command also writes `article.leanify.json` and `article.leanify.tex`. -/

#leanify_certify TypeNotations "article.tex" using TypeNotations.Proofs
