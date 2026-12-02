import TypeSubs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `TypeSubs.certificate`: every verified claim of `article.tex` holds.
`TypeSubs.verifiedK : meaningfulK ∧ claimK` is then claim `K`, as the translator states
it. The command also writes `article.leanify.json` and `article.leanify.tex`. -/

#leanify_certify TypeSubs "article.tex" using TypeSubs.Proofs
