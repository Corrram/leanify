import GapHyperJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHyperJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHyperJC1 "article.tex" using GapHyperJC1.Proofs
