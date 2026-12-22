import GapLowerJC3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLowerJC3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLowerJC3 "article.tex" using GapLowerJC3.Proofs
