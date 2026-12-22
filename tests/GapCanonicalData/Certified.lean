import GapCanonicalData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCanonicalData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCanonicalData "article.tex" using GapCanonicalData.Proofs
