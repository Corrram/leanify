import GapLieSubmoduleSeries.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLieSubmoduleSeries.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLieSubmoduleSeries "article.tex" using GapLieSubmoduleSeries.Proofs
