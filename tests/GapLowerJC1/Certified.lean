import GapLowerJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLowerJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLowerJC1 "article.tex" using GapLowerJC1.Proofs
