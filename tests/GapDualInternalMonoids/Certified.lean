import GapDualInternalMonoids.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDualInternalMonoids.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDualInternalMonoids "article.tex" using GapDualInternalMonoids.Proofs
