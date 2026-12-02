import TupleNouns.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `TupleNouns.certificate`: every verified claim of `article.tex` holds.
`TupleNouns.verifiedK : meaningfulK ∧ claimK` is then claim `K`, as the translator states
it. The command also writes `article.leanify.json` and `article.leanify.tex`. -/

#leanify_certify TupleNouns "article.tex" using TupleNouns.Proofs
