import TypeRelations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `TypeRelations.certificate`: every verified claim of `article.tex` holds.
`TypeRelations.verifiedK : meaningfulK ∧ claimK` is then claim `K`, as the translator states
it. The command also writes `article.leanify.json` and `article.leanify.tex`. -/

#leanify_certify TypeRelations "article.tex" using TypeRelations.Proofs
