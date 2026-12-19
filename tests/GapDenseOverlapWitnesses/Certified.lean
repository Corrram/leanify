import GapDenseOverlapWitnesses.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDenseOverlapWitnesses.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDenseOverlapWitnesses "article.tex" using GapDenseOverlapWitnesses.Proofs
