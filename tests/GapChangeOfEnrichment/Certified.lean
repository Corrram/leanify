import GapChangeOfEnrichment.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapChangeOfEnrichment.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapChangeOfEnrichment "article.tex" using GapChangeOfEnrichment.Proofs
