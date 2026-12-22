import GapGradedTensorWhiskerings.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGradedTensorWhiskerings.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGradedTensorWhiskerings "article.tex" using GapGradedTensorWhiskerings.Proofs
