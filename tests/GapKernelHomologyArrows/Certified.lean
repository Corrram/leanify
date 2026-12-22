import GapKernelHomologyArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapKernelHomologyArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapKernelHomologyArrows "article.tex" using GapKernelHomologyArrows.Proofs
