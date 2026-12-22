import GapOpenSchemeLimitCones.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOpenSchemeLimitCones.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOpenSchemeLimitCones "article.tex" using GapOpenSchemeLimitCones.Proofs
