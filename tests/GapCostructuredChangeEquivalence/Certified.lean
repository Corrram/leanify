import GapCostructuredChangeEquivalence.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCostructuredChangeEquivalence.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCostructuredChangeEquivalence "article.tex" using GapCostructuredChangeEquivalence.Proofs
