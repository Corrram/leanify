import GapRelativeSimplexExclusion.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRelativeSimplexExclusion.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRelativeSimplexExclusion "article.tex" using GapRelativeSimplexExclusion.Proofs
