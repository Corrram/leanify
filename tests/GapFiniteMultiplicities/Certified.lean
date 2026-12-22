import GapFiniteMultiplicities.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiniteMultiplicities.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiniteMultiplicities "article.tex" using GapFiniteMultiplicities.Proofs
