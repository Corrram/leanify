import GapSplitBeckCoforkDescent.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSplitBeckCoforkDescent.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSplitBeckCoforkDescent "article.tex" using GapSplitBeckCoforkDescent.Proofs
