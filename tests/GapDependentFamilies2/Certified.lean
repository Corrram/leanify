import GapDependentFamilies2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDependentFamilies2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDependentFamilies2 "article.tex" using GapDependentFamilies2.Proofs
