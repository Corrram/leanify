import GapGradedTensorTests.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGradedTensorTests.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGradedTensorTests "article.tex" using GapGradedTensorTests.Proofs
