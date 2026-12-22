import GapOpenChartRepresentability.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOpenChartRepresentability.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOpenChartRepresentability "article.tex" using GapOpenChartRepresentability.Proofs
