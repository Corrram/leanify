import GapDerivedPlusStalks.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDerivedPlusStalks.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDerivedPlusStalks "article.tex" using GapDerivedPlusStalks.Proofs
