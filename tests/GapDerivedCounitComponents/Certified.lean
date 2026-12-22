import GapDerivedCounitComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDerivedCounitComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDerivedCounitComponents "article.tex" using GapDerivedCounitComponents.Proofs
