import GapCanonicalHypercoverOverlap.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCanonicalHypercoverOverlap.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCanonicalHypercoverOverlap "article.tex" using GapCanonicalHypercoverOverlap.Proofs
